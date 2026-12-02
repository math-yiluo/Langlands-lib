import Langlands.Correspondence.Laumon.IsolatedNearbyCyclesSummandReductionStatement
import WeilConjectures.AlgebraicGeometry.ClosedPointResidueField
import WeilConjectures.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Algebra
import WeilConjectures.AlgebraicGeometry.Sites.EtaleTopologicalInvariance.Section
import WeilConjectures.CategoryTheory.Adjunction.UnitIsIsoTransfer
import WeilConjectures.SixFunctors.NearbyCycles.HomComp
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperNoetherianBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.WeaklyEtale
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleUpperStar
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedTriangle
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DualizingFieldChange.Tensor
import WeilConjectures.TraceFormula.Specialization.ClosedPointsSupport
import WeilConjectures.TraceFormula.Specialization.GenericVanishing

/-!
# Splitting the counit at an isolated support point

The geometric fibre of a proper morphism receives a section from the chosen geometric point.
Pure inseparability of the residue-field map at a closed point ensures that the section accounts
for the entire preimage of that point. The isolation hypothesis gives vanishing on the overlap
of the isolating open and the section's complement. Open and closed localization split the
restriction to the section, and the proper base change mate identifies this restriction with the
pullback of the original counit. This formalizes the geometric-fibre step of Laumon's proof of
Lemme (2.5.3.2).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- The residue-field map at a closed point of a locally finite-type scheme over a separably
closed field induces a universally injective spectrum map. -/
private theorem universallyInjective_residueFieldMap_of_isClosed {κ : Type u} [Field κ]
    [IsSepClosed κ] {Z Y : Scheme.{u}} (p : Z ⟶ Y) [LocallyOfFiniteType p]
    (sY : Y ⟶ Spec (.of κ)) [LocallyOfFiniteType sY] (x : Z) (hx : IsClosed {x}) :
    UniversallyInjective (Spec.map (p.residueFieldMap x)) := by
  let := (sY.residueFieldAlgebraMap (p x)).toAlgebra
  let := ((p ≫ sY).residueFieldAlgebraMap x).toAlgebra
  let := (p.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower κ (Y.residueField (p x)) (Z.residueField x) :=
    IsScalarTower.of_algebraMap_eq' (Scheme.Hom.residueFieldAlgebraMap_comp p sY x)
  have : IsPurelyInseparable κ (Z.residueField x) :=
    ((p ≫ sY).residueField_of_isClosed_of_isSepClosed x hx).2.1
  have : IsPurelyInseparable (Y.residueField (p x)) (Z.residueField x) :=
    IsPurelyInseparable.tower_top κ (Y.residueField (p x)) (Z.residueField x)
  have : IsUniversalHomeomorphism (Spec.map (p.residueFieldMap x)) :=
    (Algebra.IsUniversalHomeomorphism.of_isPurelyInseparable
      (Y.residueField (p x)) (Z.residueField x)).isUniversalHomeomorphism
  infer_instance

/-- The preimage of a point with purely inseparable residue-field extension in the geometric
fibre is a subsingleton. -/
private theorem eq_of_fst_geometricFibre {Z Y : Scheme.{u}} (p : Z ⟶ Y)
    {F : Type u} [Field F] (z : Spec (.of F) ⟶ Z)
    [UniversallyInjective (Spec.map (p.residueFieldMap (z (IsLocalRing.closedPoint F))))]
    (a b : ↥(pullback p (z ≫ p)))
    (ha : pullback.fst p (z ≫ p) a = z (IsLocalRing.closedPoint F))
    (hb : pullback.fst p (z ≫ p) b = z (IsLocalRing.closedPoint F)) : a = b := by
  let x := z (IsLocalRing.closedPoint F)
  let T : Scheme.Pullback.Triplet p (z ≫ p) := ⟨x, IsLocalRing.closedPoint F, p x, rfl, rfl⟩
  have hrad : UniversallyInjective
      (Spec.map ((Y.residueFieldCongr T.hx).inv ≫ p.residueFieldMap T.x)) := by
    change UniversallyInjective (Spec.map ((Y.residueFieldCongr (refl (p x))).inv ≫
      p.residueFieldMap x))
    simpa using (inferInstance : UniversallyInjective (Spec.map (p.residueFieldMap x)))
  have : UniversallyInjective (Spec.map T.tensorInr) :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) T.isPullback_SpecMap_tensor hrad
  have : Subsingleton (Spec T.tensor) :=
    ⟨fun a b ↦ (Spec.map T.tensorInr).injective (Subsingleton.elim _ _)⟩
  let e := Scheme.Pullback.carrierEquiv (f := p) (g := z ≫ p)
  obtain ⟨⟨Ta, a⟩, rfl⟩ := e.symm.surjective a
  obtain ⟨⟨Tb, b⟩, rfl⟩ := e.symm.surjective b
  have hTa : Ta = T := Scheme.Pullback.Triplet.ext
    ((Scheme.Pullback.carrierEquiv_symm_fst Ta a).symm.trans ha) (Subsingleton.elim _ _)
  have hTb : Tb = T := Scheme.Pullback.Triplet.ext
    ((Scheme.Pullback.carrierEquiv_symm_fst Tb b).symm.trans hb) (Subsingleton.elim _ _)
  subst Ta
  subst Tb
  rw [Subsingleton.elim a b]

/-- The geometric fibre has a section over the chosen point. Universal injectivity of the
residue-field map gives uniqueness of the point in its image over the original point. -/
private theorem exists_geometricFibre_with_unique_lift {Z Y : Scheme.{u}} (p : Z ⟶ Y)
    {F : Type u} [Field F] (z : Spec (.of F) ⟶ Z)
    [UniversallyInjective (Spec.map (p.residueFieldMap (z (IsLocalRing.closedPoint F))))] :
    ∃ (X : Scheme.{u}) (a : X ⟶ Z) (q : X ⟶ Spec (.of F)) (s : Spec (.of F) ⟶ X),
      IsPullback a q p (z ≫ p) ∧ s ≫ a = z ∧ s ≫ q = 𝟙 _ ∧
      ∀ x : X, a x = z (IsLocalRing.closedPoint F) → x = s (IsLocalRing.closedPoint F) := by
  let y := z ≫ p
  let a := pullback.fst p y
  let q := pullback.snd p y
  let s : Spec (.of F) ⟶ pullback p y := pullback.lift z (𝟙 _) (by simp [y])
  let f₀ : ↥(Spec (.of F)) := IsLocalRing.closedPoint F
  have hsa : s ≫ a = z := pullback.lift_fst _ _ _
  have hs : s ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hsz : a (s f₀) = z f₀ := congrArg (fun f : Spec (.of F) ⟶ Z ↦ f f₀) hsa
  exact ⟨pullback p y, a, q, s, IsPullback.of_hasPullback p y, hsa, hs,
    fun x hx ↦ eq_of_fst_geometricFibre p z x (s f₀) hx hsz⟩

/-- On a finite-type scheme, a bounded constructible complex vanishes on an open immersion if
its pullbacks along the geometric points in the image are zero. -/
private theorem isZero_on_open_of_geometric_stalks {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] {V X : Scheme.{u}} (q : X ⟶ Spec (.of F))
    [LocallyOfFiniteType q] [QuasiCompact q] (j : V ⟶ X) [IsOpenImmersion j]
    {K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))}
    (hK : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X) K)
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ X),
      w (IsLocalRing.closedPoint Ω) ∈ j.opensRange →
      IsZero (L((w)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K)) :
    IsZero (L((j)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K) := by
  let Λ := Profinite.padicAlgClRingObj ℓ
  let Xover := Over.mk q
  have : LocallyOfFiniteType Xover.hom := inferInstanceAs (LocallyOfFiniteType q)
  have : QuasiCompact Xover.hom := inferInstanceAs (QuasiCompact q)
  obtain ⟨s, _, hV, hs⟩ := exists_isConstructible_support (ℓ := ℓ) Xover (C := K) hK
  have hzero : IsZero (L((j.opensRange.ι)^*⟦Λ⟧).obj K) := by
    refine hV j.opensRange (Set.disjoint_left.2 fun x hx hxS ↦ ?_)
    obtain ⟨Ω, _, _, w, hw⟩ := exists_spec_sepClosure X x
    exact Set.disjoint_left.1 (hs _ w (h Ω w (by rwa [hw]))) ⟨_, hw⟩ hxS
  exact (L((j.isoOpensRange.hom)^*⟦Λ⟧).map_isZero hzero).of_iso
    ((leftDerivedUpperStarCompOfEq Λ j.isoOpensRange_hom_ι).app K)

section Localization

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- If the range of a closed immersion lies in an open `U` and a complex vanishes on the
intersection of `U` with the open complement of that range, the closed unit splits. -/
private theorem isSplitEpi_closed_unit_of_isZero_overlap {Z X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] (i : Z ⟶ X) [IsClosedImmersion i] (U : X.Opens)
    (hi : Set.range i ⊆ (U : Set X))
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (hK : IsZero (L((((U.ι ⁻¹ᵁ i.openComplement).ι ≫ U.ι))^*⟦Λ⟧).obj K)) :
    IsSplitEpi ((derivedUpperStarLowerStarAdjunction Λ i).unit.app K) := by
  let V := U.ι ⁻¹ᵁ i.openComplement
  let iU := pullback.snd i U.ι
  let jZ := pullback.fst i U.ι
  let adj := derivedUpperStarLowerStarAdjunction Λ i
  let adjU := derivedUpperStarLowerStarAdjunction Λ iU
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace V.toScheme :=
    V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsClosedImmersion iU := inferInstanceAs (IsClosedImmersion (pullback.snd i U.ι))
  have : IsOpenImmersion jZ := inferInstanceAs (IsOpenImmersion (pullback.fst i U.ι))
  have hsq : IsPullback jZ iU i U.ι := IsPullback.of_hasPullback i U.ι
  have hV : IsCompl (Set.range iU.base) (Set.range V.ι.base) := by
    rw [Scheme.Opens.range_ι]
    change IsCompl (Set.range (pullback.snd i U.ι)) (U.ι ⁻¹' (Set.range i)ᶜ)
    rw [Scheme.Pullback.range_snd]
    exact isCompl_compl
  have hunitU : IsIso (adjU.unit.app (L((U.ι)^*⟦Λ⟧).obj K)) :=
    isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isZero Λ V.ι iU hV
      (hK.of_iso ((leftDerivedUpperStarComp Λ V.ι U.ι).app K).symm)
  have hbc : IsIso (baseChangeMap Λ hsq.toCommSq) := isIso_baseChangeMap_of_weaklyEtale Λ hsq
  have hex : IsIso (Adjunction.exchangeRight adj adjU
      (pullbackSquareComparison Λ hsq.toCommSq)) := hbc
  have hunit : IsIso (L((U.ι)^*⟦Λ⟧).map (adj.unit.app K)) :=
    (Adjunction.isIso_map_unit_app_iff_of_isIso_exchangeRight_app adj adjU
      (pullbackSquareComparison Λ hsq.toCommSq) K).2 hunitU
  let T := (L((i)^*⟦Λ⟧) ⋙ R((i)_*⟦Λ⟧)).obj K
  let c := U.closedComplement
  have hc : Set.range c ⊆ Set.range i.openComplement.ι := by
    change Set.range U.closedComplement.base ⊆ Set.range i.openComplement.ι.base
    rw [U.range_closedComplement, Scheme.Opens.range_ι, i.coe_openComplement]
    exact Set.compl_subset_compl.mpr hi
  let cV := IsOpenImmersion.lift i.openComplement.ι c hc
  have hTc : IsZero (L((c)^*⟦Λ⟧).obj T) := by
    have hdis : Disjoint (Set.range i.openComplement.ι.base) (Set.range i.base) := by
      rw [Scheme.Opens.range_ι, i.coe_openComplement]
      exact disjoint_compl_left
    have hTV : IsZero (L((i.openComplement.ι)^*⟦Λ⟧).obj T) :=
      isZero_leftDerivedUpperStar_obj_rightDerivedLowerStar_obj_of_disjoint Λ
        i.openComplement.ι i hdis (L((i)^*⟦Λ⟧).obj K)
    exact (L((cV)^*⟦Λ⟧).map_isZero hTV).of_iso
      ((leftDerivedUpperStarCompOfEq Λ (IsOpenImmersion.lift_fac _ _ hc)).app T)
  have hcomp : IsCompl (Set.range c.base) (Set.range U.ι.base) := by
    change IsCompl (Set.range U.closedComplement.base) (Set.range U.ι.base)
    rw [U.range_closedComplement, Scheme.Opens.range_ι]
    exact isCompl_compl.symm
  let adjj := derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ U.ι
  obtain ⟨δ, hδ⟩ := exists_distTriang_openClosed_derived Λ U.ι c hcomp T
  have hε : IsIso (adjj.counit.app T) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hδ).1 (Functor.map_isZero _ hTc)
  let s := (adjj.homEquiv _ K).symm (inv (L((U.ι)^*⟦Λ⟧).map (adj.unit.app K)))
  have hs : s ≫ adj.unit.app K = adjj.counit.app T := by
    change (adjj.homEquiv _ K).symm _ ≫ adj.unit.app K = _
    rw [← adjj.homEquiv_naturality_right_symm, IsIso.inv_hom_id, adjj.homEquiv_symm_id]
  exact IsSplitEpi.mk' ⟨inv (adjj.counit.app T) ≫ s, by
    rw [Category.assoc, hs, IsIso.inv_hom_id]⟩

end Localization

/-- A section of a composite induces a section of its second factor. -/
private theorem isSplitEpi_of_comp {C : Type*} [Category C] {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) [IsSplitEpi (f ≫ g)] : IsSplitEpi g :=
  IsSplitEpi.mk' ⟨section_ (f ≫ g) ≫ f, (Category.assoc _ _ _).trans (IsSplitEpi.id _)⟩

/-- For adjunctions with `Lq ⋙ Li ≅ 𝟭` and `Ri` fully faithful, a splitting of the unit for `i`
at `K` gives a splitting of the counit for `q` at `K` after applying `Li`. -/
private theorem isSplitEpi_map_counit_of_isSplitEpi_unit
    {C D : Type*} [Category C] [Category D]
    {Lq : C ⥤ D} {Rq : D ⥤ C} {Li : D ⥤ C} {Ri : C ⥤ D}
    (aq : Lq ⊣ Rq) (ai : Li ⊣ Ri) (e : Lq ⋙ Li ≅ 𝟭 C) [IsIso ai.counit]
    (K : D) [IsSplitEpi (ai.unit.app K)] :
    IsSplitEpi (Li.map (aq.counit.app K)) := by
  let T := (Li ⋙ Ri).obj K
  let s := section_ (ai.unit.app K)
  have : IsIso (Li.map (ai.unit.app K)) :=
    IsIso.of_isIso_fac_right (hh := IsIso.id _) (ai.left_triangle_components K)
  have hs : IsIso (Li.map s) := by
    have h : Li.map s ≫ Li.map (ai.unit.app K) = 𝟙 _ := by
      rw [← Li.map_comp]
      change Li.map (section_ (ai.unit.app K) ≫ ai.unit.app K) = _
      rw [IsSplitEpi.id, Li.map_id]
    exact IsIso.of_isIso_fac_right (hh := IsIso.id _) h
  have : (Lq ⋙ Li).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  have hε : IsIso (Li.map (aq.counit.app T)) := by
    have h := (aq.comp ai).isIso_counit_app_of_iso (e.app (Li.obj K)).symm
    rw [aq.comp_counit_app ai] at h
    change IsIso (Li.map (aq.counit.app T) ≫ ai.counit.app (Li.obj K)) at h
    exact IsIso.of_isIso_comp_right _ (ai.counit.app (Li.obj K))
  have hnat : Li.map ((Rq ⋙ Lq).map s) ≫ Li.map (aq.counit.app K) =
      Li.map (aq.counit.app T) ≫ Li.map s := by
    simpa only [Functor.map_comp, Functor.id_map, Functor.id_obj] using
      congrArg (fun f ↦ Li.map f) (aq.counit.naturality s)
  have : IsIso (Li.map ((Rq ⋙ Lq).map s) ≫ Li.map (aq.counit.app K)) := by
    rw [hnat]
    infer_instance
  exact isSplitEpi_of_comp (Li.map ((Rq ⋙ Lq).map s)) (Li.map (aq.counit.app K))

/-- Changing the functor by a natural isomorphism preserves splittings of the image of a map. -/
private theorem isSplitEpi_map_of_iso {C D : Type*} [Category C] [Category D]
    {F F' : C ⥤ D} (e : F ≅ F') {A B : C} (f : A ⟶ B) (hf : IsSplitEpi (F'.map f)) :
    IsSplitEpi (F.map f) := by
  have h : F.map f = e.hom.app A ≫ F'.map f ≫ e.inv.app B := by
    rw [← Category.assoc, ← e.hom.naturality f, Category.assoc, e.hom_inv_id_app,
      Category.comp_id]
  rw [h]
  infer_instance

/-- A factorization through a split epimorphism preceded by an isomorphism splits the
last factor of any other factorization, after applying a functor. -/
private theorem isSplitEpi_map_of_comp_eq {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B B' E : C} {a : A ⟶ B} {b : B ⟶ E}
    {a' : A ⟶ B'} {b' : B' ⟶ E} (h : a ≫ b = a' ≫ b')
    (ha : IsIso a) (hb : IsSplitEpi (F.map b)) : IsSplitEpi (F.map b') := by
  have hmap : F.map a ≫ F.map b = F.map a' ≫ F.map b' := by
    simpa only [Functor.map_comp] using congrArg (fun f ↦ F.map f) h
  have : IsSplitEpi (F.map a' ≫ F.map b') :=
    hmap ▸ (inferInstance : IsSplitEpi (F.map a ≫ F.map b))
  exact isSplitEpi_of_comp (F.map a') (F.map b')

section Counit

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The counit for `p` splits after pullback along `z`. -/
private def pullbackCounitSplits {Z Y T : Scheme.{u}} (p : Z ⟶ Y) (z : T ⟶ Z)
    (G : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) : Prop :=
  IsSplitEpi (L((z)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ p).counit.app G))

/-- The fibre counit on the pullback of `G` splits after restriction along `s`. -/
private def fibreCounitSplits {Z X T : Scheme.{u}} (a : X ⟶ Z) (q : X ⟶ T) (s : T ⟶ X)
    (G : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) : Prop :=
  pullbackCounitSplits Λ q s (L((a)^*⟦Λ⟧).obj G)

/-- The base change map of `sq` is invertible at `G`. -/
private def baseChangeAppIsIso {Z Y X T : Scheme.{u}}
    {p : Z ⟶ Y} {a : X ⟶ Z} {q : X ⟶ T} {y : T ⟶ Y} (sq : CommSq a q p y)
    (G : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) : Prop :=
  IsIso ((baseChangeMap Λ sq).app G)

/-- Localizing at a closed section whose isolating open has zero overlap with its complement
splits the pullback of the counit for the projection. -/
private theorem isSplitEpi_map_counit_of_isZero_overlap {T X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] (q : X ⟶ T) (s : T ⟶ X) [IsClosedImmersion s]
    (hs : s ≫ q = 𝟙 T) (U : X.Opens) (hRange : Set.range s ⊆ (U : Set X))
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (hOverlap : IsZero (L((((U.ι ⁻¹ᵁ s.openComplement).ι ≫ U.ι))^*⟦Λ⟧).obj K)) :
    IsSplitEpi (L((s)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ q).counit.app K)) := by
  have := isSplitEpi_closed_unit_of_isZero_overlap Λ s U hRange K hOverlap
  have e : L((q)^*⟦Λ⟧) ⋙ L((s)^*⟦Λ⟧) ≅ 𝟭 _ :=
    (leftDerivedUpperStarCompOfEq Λ hs).symm ≪≫ leftDerivedUpperStarId Λ T
  exact isSplitEpi_map_counit_of_isSplitEpi_unit (derivedUpperStarLowerStarAdjunction Λ q)
    (derivedUpperStarLowerStarAdjunction Λ s) e K

/-- The mate identity carries a splitting of the fibre counit to a splitting of the original
counit at the geometric point when the base change map is invertible. -/
private theorem isSplitEpi_map_counit_of_isIso_baseChange {Z Y X T : Scheme.{u}}
    {p : Z ⟶ Y} {a : X ⟶ Z} {q : X ⟶ T} {y : T ⟶ Y} {s : T ⟶ X} {z : T ⟶ Z}
    (sq : CommSq a q p y) (hs : s ≫ a = z)
    (G : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z)))
    (hβ : baseChangeAppIsIso Λ sq G) (hεq : fibreCounitSplits Λ a q s G) :
    pullbackCounitSplits Λ p z G := by
  have : IsIso ((baseChangeMap Λ sq).app G) := hβ
  have hβ' := Functor.map_isIso L((q)^*⟦Λ⟧) ((baseChangeMap Λ sq).app G)
  have h := isSplitEpi_map_of_comp_eq L((s)^*⟦Λ⟧)
    (map_baseChangeMap_app_comp_counit_ambient Λ sq G) hβ'
    (show IsSplitEpi (L((s)^*⟦Λ⟧).map
      ((derivedUpperStarLowerStarAdjunction Λ q).counit.app (L((a)^*⟦Λ⟧).obj G))) from hεq)
  exact isSplitEpi_map_of_iso (leftDerivedUpperStarCompOfEq Λ hs)
    ((derivedUpperStarLowerStarAdjunction Λ p).counit.app G) h

end Counit

/-- Stalk vanishing off the chosen point gives the overlap vanishing needed to localize the
fibre counit. The uniqueness hypothesis ensures that a point in the overlap maps away from
the chosen closed point of `Z`. -/
private theorem isSplitEpi_geometricFibre_counit_of_isolatedSupport
    {ℓ : ℕ} [Fact ℓ.Prime] {Z Y X : Scheme.{u}} {p : Z ⟶ Y} {F : Type u} [Field F]
    (z : Spec (.of F) ⟶ Z) (a : X ⟶ Z) (q : X ⟶ Spec (.of F)) [IsProper q]
    (s : Spec (.of F) ⟶ X) [IsClosedImmersion s]
    (hs : s ≫ q = 𝟙 _) (hsa : s ≫ a = z) (haq : a ≫ p = q ≫ z ≫ p)
    (hUnique : ∀ x : X, a x = z (IsLocalRing.closedPoint F) → x = s (IsLocalRing.closedPoint F))
    (G : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Z)))
    (hG : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Z) G)
    (U : Z.Opens) (hzU : z (IsLocalRing.closedPoint F) ∈ U)
    (hU : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ Z),
      w (IsLocalRing.closedPoint Ω) ∈ U →
      p (w (IsLocalRing.closedPoint Ω)) = p (z (IsLocalRing.closedPoint F)) →
      w (IsLocalRing.closedPoint Ω) ≠ z (IsLocalRing.closedPoint F) →
      IsZero (L((w)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj G)) :
    fibreCounitSplits (Profinite.padicAlgClRingObj ℓ) a q s G := by
  let Λ := Profinite.padicAlgClRingObj ℓ
  let f₀ : ↥(Spec (.of F)) := IsLocalRing.closedPoint F
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType q
  let K := L((a)^*⟦Λ⟧).obj G
  have hK : boundedConstructible (condensedRingObj Λ X) K :=
    boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λ a G hG
  let U' := a ⁻¹ᵁ U
  let V := U'.ι ⁻¹ᵁ s.openComplement
  let j := V.ι ≫ U'.ι
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (V.ι ≫ U'.ι))
  have hRange : Set.range s ⊆ (U' : Set X) := by
    rintro _ ⟨t, rfl⟩
    change a (s t) ∈ U
    rw [← Scheme.Hom.comp_apply, hsa, Subsingleton.elim t f₀]
    exact hzU
  have hOverlap : IsZero (L((j)^*⟦Λ⟧).obj K) := by
    refine isZero_on_open_of_geometric_stalks q j hK fun Ω _ _ w hw ↦ ?_
    let x := w (IsLocalRing.closedPoint Ω)
    obtain ⟨v, hv⟩ := Scheme.Hom.mem_opensRange.mp hw
    change j v = x at hv
    have hxU : a x ∈ U := by
      rw [← hv]
      exact (V.ι v).2
    have hxs : x ∉ Set.range s := by
      rw [← hv]
      exact v.2
    have hpx : p (a x) = p (z f₀) := by
      change (a ≫ p) x = (z ≫ p) f₀
      rw [haq, Scheme.Hom.comp_apply, Subsingleton.elim (q x) f₀]
    have hxz : a x ≠ z f₀ := fun h ↦ hxs ⟨f₀, (hUnique x h).symm⟩
    exact (hU Ω (w ≫ a) hxU hpx hxz).of_iso ((leftDerivedUpperStarComp Λ w a).app G).symm
  exact isSplitEpi_map_counit_of_isZero_overlap Λ q s hs U' hRange K hOverlap

/-- Rational adic proper base change applies to a pullback along a field-valued point
of a scheme locally of finite type over a field in which `ℓ` is invertible. -/
private theorem isIso_baseChangeMap_app_of_geometricFibre
    {ℓ : ℕ} [Fact ℓ.Prime] {κ F : Type u} [Field κ] [Field F] (hℓ : ringChar κ ≠ ℓ)
    {Z Y X : Scheme.{u}} (sY : Y ⟶ Spec (.of κ)) [LocallyOfFiniteType sY] [QuasiCompact sY]
    {p : Z ⟶ Y} [IsProper p] {a : X ⟶ Z} {q : X ⟶ Spec (.of F)}
    {y : Spec (.of F) ⟶ Y} (hsq : IsPullback a q p y)
    (G : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Z)))
    (hG : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Z) G) :
    baseChangeAppIsIso (Profinite.padicAlgClRingObj ℓ) hsq.toCommSq G := by
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType sY
  have : Fact (ringChar κ ≠ ℓ) := ⟨hℓ⟩
  have : Fact (ringChar F ≠ ℓ) := ⟨(ringChar_eq_of_spec F (y ≫ sY)).symm ▸ hℓ⟩
  unfold baseChangeAppIsIso
  cast_proofs isIso_baseChangeMap_app_padicAlgCl_of_isProper ℓ sY (𝟙 (Spec (.of F)))
    hsq.toCommSq hsq G hG

/-- The pullback of the proper adjunction counit to an isolated closed support point splits. -/
theorem isolatedSupportCounitSplit : IsolatedSupportCounitSplitStatement.{u} := by
  intro ℓ _ κ _ _ hℓ Z Y _ sY _ _ _ _ _ _ p _ _ G hG F _ _ z hz hisol
  change pullbackCounitSplits (Profinite.padicAlgClRingObj ℓ) p z G
  obtain ⟨U, hzU, hU⟩ := hisol
  have : UniversallyInjective (Spec.map (p.residueFieldMap (z (IsLocalRing.closedPoint F)))) :=
    universallyInjective_residueFieldMap_of_isClosed p sY _ hz
  obtain ⟨X, a, q, s, hsq, hsa, hs, hUnique⟩ := exists_geometricFibre_with_unique_lift p z
  have : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) hsq inferInstance
  have : IsClosedImmersion s := IsClosedImmersion.of_section_of_isSeparated q s hs
  have hεq := isSplitEpi_geometricFibre_counit_of_isolatedSupport z a q s hs hsa hsq.w
    hUnique G hG U hzU hU
  have hβ := isIso_baseChangeMap_app_of_geometricFibre hℓ sY hsq G hG
  exact isSplitEpi_map_counit_of_isIso_baseChange (Profinite.padicAlgClRingObj ℓ)
    hsq.toCommSq hsa G hβ hεq

end Langlands.Henniart.Laumon
