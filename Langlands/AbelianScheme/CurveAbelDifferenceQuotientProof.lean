import Langlands.AbelianScheme.CurveAbelDifferencePointLifting
import Langlands.AbelianScheme.CurveAbelDifferenceQuotientReduction
import Langlands.AlgebraicGeometry.DvrStableNormalization.NormalLift
import Langlands.AlgebraicGeometry.HenselianBirationalSolution.GraphClosure
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-! # The Abel difference quotient property by a proper scheme-theoretic image -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

namespace Langlands.AbelianScheme

private theorem lift_algClosedPoint {X Y : Scheme.{u}} (p : X ⟶ Y) [Surjective p]
    [LocallyOfFiniteType p] (K : Type u) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ Y) :
    ∃ x : Spec (.of K) ⟶ X, x ≫ p = y := by
  let q := pullback.snd p y
  have : Surjective q := inferInstanceAs (Surjective (pullback.snd p y))
  have : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (pullback.snd p y))
  let t : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨w, -⟩ := q.surjective t
  have : JacobsonSpace ↥(pullback p y) := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨z, -, hz⟩ := nonempty_inter_closedPoints (Z := Set.univ)
    ⟨w, trivial⟩ isClosed_univ.isLocallyClosed
  have hz' : IsClosed {z} := hz
  refine ⟨pointOfClosedPoint q z hz' ≫ pullback.fst p y, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp, Category.id_comp]

private theorem isIso_of_integral_of_surjective_genericStalk {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (p : X ⟶ Y) [IsIntegralHom p] [Surjective p]
    (hY : Langlands.AlgebraicGeometry.HasNormalStalks Y)
    (hη : Function.Surjective (p.stalkMap (genericPoint X))) : IsIso p := by
  have hGeneric : p (genericPoint X) = genericPoint Y := by
    apply IsGenericPoint.eq _ (genericPoint_spec Y)
    simpa only [Set.image_univ, p.denseRange.closure_range] using
      (genericPoint_spec X).image p.continuous
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _) _
    (iSup_affineOpens_eq_top Y)).mpr fun U ↦ ?_
  change IsIso (p ∣_ U.1)
  by_cases hU : Nonempty U.1
  · rw [isIso_morphismRestrict_iff_isIso_app _ U.2]
    let A := Γ(Y, U.1)
    let V := p ⁻¹ᵁ U.1
    let B := Γ(X, V)
    have hUY : genericPoint Y ∈ U.1 :=
      ((genericPoint_spec Y).mem_open_set_iff U.1.isOpen).mpr (by simpa using hU)
    have hFY : p (genericPoint X) ∈ U.1 := hGeneric.symm ▸ hUY
    have hVX : genericPoint X ∈ V := hFY
    let : Nonempty V := ⟨⟨_, hVX⟩⟩
    let : Algebra A B := (p.app U.1).hom.toAlgebra
    let : Algebra A X.functionField :=
      ((X.germToFunctionField V).hom.comp (p.app U.1).hom).toAlgebra
    have : IsScalarTower A B X.functionField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let g := (Y.presheaf.stalkCongr (.of_eq hGeneric.symm)).hom
    let e : Y.functionField →ₐ[A] X.functionField :=
      { (g ≫ p.stalkMap (genericPoint X)).hom with
        commutes' := fun a ↦ by
          change ((Y.germToFunctionField U.1 ≫ g ≫ p.stalkMap (genericPoint X)) a) =
            ((p.app U.1 ≫ X.germToFunctionField V) a)
          have hg : Y.germToFunctionField U.1 ≫ g =
              Y.presheaf.germ U.1 (p (genericPoint X)) hFY :=
            Y.presheaf.germ_stalkSpecializes hUY (.of_eq hGeneric)
          rw [← Category.assoc, hg, p.germ_stalkMap _ _ hFY] }
    have : IsFractionRing A Y.functionField :=
      functionField_isFractionRing_of_isAffineOpen Y U.1 U.2
    have he : Function.Bijective e := ⟨e.injective, hη.comp (ConcreteCategory.bijective_of_isIso g).2⟩
    have : IsFractionRing A X.functionField := IsFractionRing.of_algEquiv (AlgEquiv.ofBijective e he)
    have hNormal : IsIntegrallyClosed A := by
      apply IsIntegrallyClosed.of_localization_maximal
      intro P _ hP
      have := hP.isPrime
      exact (Langlands.AlgebraicGeometry.DvrStableNormalization.localization_normal_of_hasNormalStalks
        hY U.2 P).2
    have hInj : Function.Injective (algebraMap B X.functionField) := X.germToFunctionField_injective V
    have hIntegral : Algebra.IsIntegral A B := algebraMap_isIntegral_iff.mp (p.isIntegral_app _ U.2)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨fun a b hab ↦ IsFractionRing.injective A X.functionField
      (congrArg (algebraMap B X.functionField) hab), ?_⟩
    intro b
    obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff X.functionField).mp hNormal
      ((hIntegral.isIntegral b).map (IsScalarTower.toAlgHom A B X.functionField))
    exact ⟨a, hInj ha⟩
  · have hEmpty : IsEmpty U.1 := not_nonempty_iff.mp hU
    have : IsEmpty U.1.toScheme := hEmpty
    exact isIso_of_isEmpty (p ∣_ U.1)

/-- A lift over the separable closure forces the generic residue extension of a universally
injective map to be trivial. -/
private theorem surjective_genericStalk_of_sepLift {X Y : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Y) [UniversallyInjective p]
    (hLift : ∀ (K : Type u) [Field K] [IsSepClosed K] (y : Spec (.of K) ⟶ Y),
      ∃ x : Spec (.of K) ⟶ X, x ≫ p = y) :
    Function.Surjective (p.stalkMap (genericPoint X)) := by
  let ξ : X := genericPoint X
  let F := Y.residueField (p ξ)
  let E := X.residueField ξ
  let K := SeparableClosure F
  let s := Spec.map (CommRingCat.ofHom (algebraMap F K))
  obtain ⟨i, hi⟩ := hLift K (s ≫ Y.fromSpecResidueField (p ξ))
  let e := X.SpecToEquivOfField K
  have hform := e.symm_apply_apply i
  change Spec.map (e i).2 ≫ X.fromSpecResidueField (e i).1 = i at hform
  have hz : (e i).1 = ξ := by
    apply p.injective
    let t : Spec (.of K) := IsLocalRing.closedPoint K
    change p (i t) = p ξ
    rw [← Scheme.Hom.comp_apply, hi, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  let σ : E ⟶ CommRingCat.of K := (X.residueFieldCongr hz.symm).hom ≫ (e i).2
  have hσ : Spec.map σ ≫ X.fromSpecResidueField ξ = i := by
    simp only [σ, Spec.map_comp_assoc, Scheme.residueFieldCongr_fromSpecResidueField, hform]
  let ρ : F ⟶ E := p.residueFieldMap ξ
  have hComp : ρ ≫ σ = CommRingCat.ofHom (algebraMap F K) := by
    apply Spec.map_injective
    apply (cancel_mono (Y.fromSpecResidueField (p ξ))).mp
    rw [Spec.map_comp_assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc, hσ, hi]
  let : Algebra F E := ρ.hom.toAlgebra
  have hRadicial : Function.Injective p ∧ ∀ x, (p.residueFieldMap x).hom.IsPurelyInseparable :=
    ((tfae_universallyInjective p).out 1 3).mp ‹UniversallyInjective p›
  have : IsPurelyInseparable F E := hRadicial.2 ξ
  let σ₀ : E →ₐ[F] K := ⟨σ.hom, fun a ↦ congrArg (fun t : F ⟶ CommRingCat.of K ↦ t a) hComp⟩
  have : Algebra.IsSeparable F E := Algebra.IsSeparable.of_algHom F K σ₀
  have hRes : Function.Surjective ρ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable F E
  intro x
  obtain ⟨y, hy⟩ := hRes (X.residue ξ x)
  obtain ⟨z, hz⟩ := Y.residue_surjective (p ξ) y
  refine ⟨z, (show Function.Injective (X.residue ξ) from
    (X.residue ξ).hom.injective) ?_⟩
  change (p.stalkMap ξ ≫ X.residue ξ) z = X.residue ξ x
  rw [← Scheme.residue_residueFieldMap]
  exact (congrArg ρ hz).trans hy

/-- A morphism constant on geometric fibres descends through a proper surjection with normal
integral target if the target's points over separably closed fields lift. -/
private theorem factor_of_proper_of_sepLift {S X Y Z : Scheme.{u}} [IsReduced X] [IsIntegral Y]
    (g : Y ⟶ S) (q : Z ⟶ S) [IsSeparated q] (a : X ⟶ Y) [IsProper a] [Surjective a]
    (b : X ⟶ Z) (hab : a ≫ g = b ≫ q) (hY : Langlands.AlgebraicGeometry.HasNormalStalks Y)
    (hLift : ∀ (K : Type u) [Field K] [IsSepClosed K] (y : Spec (.of K) ⟶ Y),
      ∃ x : Spec (.of K) ⟶ X, x ≫ a = y)
    (hConst : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x₁ x₂ : Spec (.of K) ⟶ X),
      x₁ ≫ a = x₂ ≫ a → x₁ ≫ b = x₂ ≫ b) :
    ∃ f : Y ⟶ Z, a ≫ f = b ∧ f ≫ q = g := by
  let γ := pullback.lift a b hab
  have hFst : γ ≫ pullback.fst g q = a := pullback.lift_fst _ _ _
  have hSnd : γ ≫ pullback.snd g q = b := pullback.lift_snd _ _ _
  have : IsProper (γ ≫ pullback.fst g q) := hFst.symm ▸ ‹IsProper a›
  have : IsProper γ := IsProper.of_comp γ (pullback.fst g q)
  have : IsProper (γ.toImage ≫ γ.imageι) := γ.toImage_imageι.symm ▸ ‹IsProper γ›
  have : IsProper γ.toImage := IsProper.of_comp γ.toImage γ.imageι
  have : Surjective γ.toImage := Surjective.of_universallyClosed_of_isDominant γ.toImage
  let p := γ.imageι ≫ pullback.fst g q
  have hp : γ.toImage ≫ p = a := by rw [← Category.assoc, γ.toImage_imageι, hFst]
  have : Surjective (γ.toImage ≫ p) := hp.symm ▸ ‹Surjective a›
  have : Surjective p := Surjective.of_comp γ.toImage p
  have : UniversallyClosed (γ.toImage ≫ p) := hp.symm ▸ inferInstanceAs (UniversallyClosed a)
  have : UniversallyClosed p := UniversallyClosed.of_comp_surjective γ.toImage p
  have : IsSeparated p := inferInstanceAs (IsSeparated (γ.imageι ≫ pullback.fst g q))
  have hAlgClosed (K : Type u) [Field K] [IsAlgClosed K] (i j : Spec (.of K) ⟶ γ.image)
      (h : i ≫ p = j ≫ p) : i = j := by
    obtain ⟨x₁, hx₁⟩ := lift_algClosedPoint γ.toImage K i
    obtain ⟨x₂, hx₂⟩ := lift_algClosedPoint γ.toImage K j
    have hx : x₁ ≫ a = x₂ ≫ a := calc
      x₁ ≫ a = (x₁ ≫ γ.toImage) ≫ p := by rw [Category.assoc, hp]
      _ = (x₂ ≫ γ.toImage) ≫ p := by rw [hx₁, hx₂, h]
      _ = x₂ ≫ a := by rw [Category.assoc, hp]
    have hy := hConst K x₁ x₂ hx
    apply (cancel_mono γ.imageι).mp
    rw [← hx₁, ← hx₂, Category.assoc, γ.toImage_imageι, Category.assoc, γ.toImage_imageι]
    apply pullback.hom_ext <;> simp only [Category.assoc, hFst, hSnd, hx, hy]
  have : UniversallyInjective p := ((tfae_universallyInjective p).out 1 2).mpr (by
    intro K _ i j h
    let K' := AlgebraicClosure K
    let t := Spec.map (CommRingCat.ofHom (algebraMap K K'))
    have : Surjective t := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint K', Subsingleton.elim _ _⟩⟩
    exact ext_of_isDominant_of_isSeparated p h t
      (hAlgClosed K' (t ≫ i) (t ≫ j) (by simp only [Category.assoc, h])))
  let e := (Equiv.ofBijective p ⟨p.injective, p.surjective⟩).toHomeomorphOfContinuousClosed
    p.continuous p.isClosedMap
  have : IsAffineHom p := isAffineHom_of_isInducing p e.isInducing p.isClosedMap.isClosed_range
  have : IsIntegralHom p := IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr
    ⟨inferInstance, inferInstance⟩
  have : IsReduced γ.image := Langlands.AlgebraicGeometry.HenselianBirationalSolution.isReduced_image γ
  have : IrreducibleSpace ↥γ.image := e.irreducibleSpace_iff.mpr inferInstance
  have : IsIntegral γ.image := isIntegral_of_irreducibleSpace_of_isReduced _
  have hLift' (K : Type u) [Field K] [IsSepClosed K] (y : Spec (.of K) ⟶ Y) :
      ∃ x : Spec (.of K) ⟶ γ.image, x ≫ p = y := by
    obtain ⟨x, hx⟩ := hLift K y
    exact ⟨x ≫ γ.toImage, by rw [Category.assoc, hp, hx]⟩
  have : IsIso p := isIso_of_integral_of_surjective_genericStalk p hY
    (surjective_genericStalk_of_sepLift p hLift')
  let f := inv p ≫ γ.imageι ≫ pullback.snd g q
  refine ⟨f, ?_, ?_⟩
  · change a ≫ inv p ≫ γ.imageι ≫ pullback.snd g q = b
    rw [← hp, Category.assoc, IsIso.hom_inv_id_assoc, γ.toImage_imageι_assoc, hSnd]
  · have hProj : γ.imageι ≫ pullback.snd g q ≫ q = p ≫ g := by
      change γ.imageι ≫ pullback.snd g q ≫ q = (γ.imageι ≫ pullback.fst g q) ≫ g
      rw [Category.assoc, pullback.condition]
    change (inv p ≫ γ.imageι ≫ pullback.snd g q) ≫ q = g
    rw [Category.assoc, Category.assoc, hProj, IsIso.inv_hom_id_assoc]

open CurveAbelDifferenceQuotient in
/-- The Abel difference quotient property holds in every degree at least the arithmetic genus. -/
theorem curveAbelDifferenceQuotientStatement : CurveAbelDifferenceQuotientStatement.{u} := by
  intro k _ C c _ _ _ J r
  let : C.Over (Spec (.of k)) := ⟨c⟩
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := .of_smooth_of_geometricallyConnected c
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 c›
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper c›
  have : GeometricallyIntegral (C ↘ Spec (.of k)) := ‹GeometricallyIntegral c›
  let g := Scheme.arithmeticGenus k C
  obtain ⟨J', _, r', hProper, hDim, hIntegral, -⟩ :=
    exists_commGrpObj_representableBy_picardFunctorDegree (SeparableClosure k) C g rfl
  let jIso := r.uniqueUpToIso r'
  have hj : jIso.hom.left ≫ J'.hom = J.hom := Over.w jIso.hom
  have : IsIso jIso.hom.left := inferInstance
  have : IsProper J.hom := hj ▸ (show IsProper (jIso.hom.left ≫ J'.hom) from inferInstance)
  have : Smooth J'.hom := SmoothOfRelativeDimension.smooth g J'.hom
  have : Smooth J.hom := hj ▸ (show Smooth (jIso.hom.left ≫ J'.hom) from inferInstance)
  have : IsIntegral J'.left := GeometricallyIntegral.isIntegral_of_subsingleton J'.hom
  have : IsIntegral J.left := IsIntegral.of_isIso jIso.inv.left
  have hNormal := Langlands.AlgebraicGeometry.smoothNormalDomainStalks (.of k) J.hom ‹Smooth J.hom›
  refine ⟨g, fun d hd H e Z hZ Ψ hΨ ↦ ?_⟩
  let α := curveAbelDifferenceMap c r e
  have : IsProper H.hom := (isProper_and_geometricallyIntegral_of_representableBy_hilbertPresheaf_curve
    c d H e).1
  have : SmoothOfRelativeDimension d H.hom :=
    smoothOfRelativeDimension_of_representableBy_hilbertPresheaf c
      (isRepresentable_hilbertPresheaf_curve c) d H e
  have : Smooth H.hom := SmoothOfRelativeDimension.smooth d H.hom
  have : Smooth (H ⊗ H).hom := by
    change Smooth (pullback.fst H.hom H.hom ≫ H.hom)
    infer_instance
  have : IsReduced (H ⊗ H).left := isReduced_of_smooth (H ⊗ H).hom
  have : IsProper (H ⊗ H).hom := by
    change IsProper (pullback.fst H.hom H.hom ≫ H.hom)
    infer_instance
  have : IsProper (α.left ≫ J.hom) := (Over.w α).symm ▸ ‹IsProper (H ⊗ H).hom›
  have : IsProper α.left := IsProper.of_comp α.left J.hom
  have : Surjective α.left := surjective_curveAbelDifferenceMap_of_genus_le c hd e r
  have : IsSeparated Z.hom := hZ
  have hConst (K : Type u) [Field K] [IsAlgClosed K] (x₁ x₂ : Spec (.of K) ⟶ (H ⊗ H).left)
      (h : x₁ ≫ α.left = x₂ ≫ α.left) : x₁ ≫ Ψ.left = x₂ ≫ Ψ.left := by
    let φ := Spec.preimage (x₁ ≫ (H ⊗ H).hom)
    let : Algebra k K := φ.hom.toAlgebra
    let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    have hT : x₁ ≫ (H ⊗ H).hom = T.hom := (Spec.map_preimage (x₁ ≫ (H ⊗ H).hom)).symm
    have hBase : x₂ ≫ (H ⊗ H).hom = x₁ ≫ (H ⊗ H).hom := by
      simpa only [Category.assoc, Over.w α] using
        congrArg (fun j : Spec (.of K) ⟶ J.left ↦ j ≫ J.hom) h.symm
    have hT' : x₂ ≫ (H ⊗ H).hom = T.hom := hBase.trans hT
    let u₁ : T ⟶ H ⊗ H := Over.homMk x₁ hT
    let u₂ : T ⟶ H ⊗ H := Over.homMk x₂ hT'
    have h' : u₁ ≫ α = u₂ ≫ α := by
      ext1
      exact h
    exact congrArg CommaMorphism.left (comp_eq_of_isAlgClosed c r e Ψ hΨ K u₁ u₂ h')
  obtain ⟨f, hf, hfOver⟩ := factor_of_proper_of_sepLift J.hom Z.hom α.left Ψ.left
    ((Over.w α).trans (Over.w Ψ).symm) hNormal
    (curveAbelDifferencePointLifting k C c d hd H J e r) hConst
  let f' : J ⟶ Z := Over.homMk f hfOver
  refine ⟨f', fun T x y hx hy D E hD hE L hL ↦ ?_⟩
  have hL' : L = curveDivisorDifference c D E := Subtype.ext (by
    rw [hL]
    change _ = abelClass c D * (abelClass c E)⁻¹
    rw [abelClass_eq_prod c D x hx hD, abelClass_eq_prod c E y hy hE])
  rw [hL', ← lift_comp_curveAbelDifferenceMap, Category.assoc]
  congr 1
  ext1
  exact hf

end Langlands.AbelianScheme
