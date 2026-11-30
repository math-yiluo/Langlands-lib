import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.SplitCoverEmbeddings
import Langlands.Correspondence.Laumon.EndSplitRamification
import Langlands.Correspondence.Laumon.ProjectiveCoverDegreeOne
import WeilConjectures.AlgebraicGeometry.Curve.NormalSmooth
import WeilConjectures.Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Connected covers of the punctured line split at both ends are trivial

`isIso_of_isSplitCoverAt`: a connected finite étale cover of `𝔾_m` over an algebraically closed
field which is split at `0` and at `∞` is an isomorphism. The normalization
`Y` of `ℙ¹` in the cover is a smooth proper connected curve with ramification index `1` at every
closed point, hence of degree `1` over `ℙ¹` (`finrank_eq_one_of_forall_ramificationIndex_eq_one`),
and a finite birational morphism to `𝔾_m` is an isomorphism
(`isIso_of_functionFieldMap_surjective`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- The map of function fields is contravariantly functorial. -/
theorem functionFieldMap_comp {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (g : X ⟶ Y) (h : Y ⟶ Z) (hg : g (genericPoint X) = genericPoint Y)
    (hh : h (genericPoint Y) = genericPoint Z) :
    (g ≫ h).functionFieldMap (by rw [Scheme.Hom.comp_apply, hg, hh]) =
      h.functionFieldMap hh ≫ g.functionFieldMap hg := by
  simp only [Scheme.Hom.functionFieldMap, Scheme.Hom.stalkMap_comp, Category.assoc]
  rw [← Scheme.Hom.stalkSpecializes_stalkMap_assoc h _ _ (specializes_of_eq hg),
    TopCat.Presheaf.stalkSpecializes_comp_assoc]
  rfl

/-- The germs at the generic points intertwine a morphism of integral schemes with its map of
function fields. -/
theorem germ_comp_functionFieldMap {P Y : Scheme.{u}} [IsIntegral P] [IsIntegral Y] (p : P ⟶ Y)
    (hgen : p (genericPoint P) = genericPoint Y) :
    Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ p.functionFieldMap hgen =
      p.appTop ≫ P.presheaf.germ ⊤ (genericPoint P) trivial := by
  rw [Scheme.Hom.functionFieldMap, ← Category.assoc]
  erw [TopCat.Presheaf.germ_stalkSpecializes]
  exact Scheme.Hom.germ_stalkMap p ⊤ (genericPoint P) trivial

/-- **A finite morphism of integral affine schemes onto a normal one which is birational is an
isomorphism.** If the map of function fields is surjective and `Γ(Y)` is integrally closed, the
map `Γ(Y) → Γ(P)` is bijective: every section of `P` is integral over `Γ(Y)` and lies in the
function field of `Y`. -/
theorem isIso_of_functionFieldMap_surjective {P Y : Scheme.{u}} [IsIntegral P] [IsIntegral Y]
    [IsAffine P] [IsAffine Y] [IsIntegrallyClosed Γ(Y, ⊤)] (p : P ⟶ Y) [IsFinite p]
    (hgen : p (genericPoint P) = genericPoint Y)
    (hs : Function.Surjective (p.functionFieldMap hgen).hom) : IsIso p := by
  have hsq := congr(($(germ_comp_functionFieldMap p hgen)).hom)
  have hGY := germ_injective_of_isIntegral Y (genericPoint Y) (U := ⊤) trivial
  have hGP := germ_injective_of_isIntegral P (genericPoint P) (U := ⊤) trivial
  have hinj : Function.Injective p.appTop.hom := by
    intro a b h
    apply hGY
    apply (p.functionFieldMap hgen).hom.injective
    have h1 := congrArg (fun z => (p.functionFieldMap hgen).hom
      ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom z)) (show a = a from rfl)
    simp only at h1
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← CommRingCat.hom_comp, hsq,
      CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply, h]
  have hsurj : Function.Surjective p.appTop.hom := by
    intro b
    obtain ⟨k, hk⟩ := hs ((P.presheaf.germ ⊤ (genericPoint P) trivial).hom b)
    have hfin : (p.app ⊤).hom.Finite := p.finite_app ⊤ (isAffineOpen_top Y)
    obtain ⟨q, hq, hqb⟩ := hfin.to_isIntegral b
    have : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen Y ⊤ (isAffineOpen_top Y)
    have hal : algebraMap Γ(Y, ⊤) Y.functionField =
        (Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom := rfl
    have hkint : _root_.IsIntegral Γ(Y, ⊤) k := by
      refine ⟨q, hq, ?_⟩
      apply (p.functionFieldMap hgen).hom.injective
      have hsq' : (p.functionFieldMap hgen).hom.comp
          (Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom =
          (P.presheaf.germ ⊤ (genericPoint P) trivial).hom.comp (p.app ⊤).hom := by
        have := hsq
        simp only [CommRingCat.hom_comp] at this
        exact this
      rw [map_zero, Polynomial.hom_eval₂, hal, hsq', hk]
      have := Polynomial.hom_eval₂ q (p.app ⊤).hom
        (P.presheaf.germ ⊤ (genericPoint P) trivial).hom b
      rw [hqb] at this
      exact this.symm.trans (map_zero _)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hkint
    refine ⟨a, hGP ?_⟩
    have := congrArg (fun z ↦ z a) hsq
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at this
    rw [← this, ← hk, ← ha, hal]
  have : IsIso p.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (arrowIsoSpecΓOfIsAffine p)).mpr (inferInstanceAs (IsIso (Spec.map p.appTop)))

/-- The map of function fields of a formally unramified morphism of finite type between integral
schemes is separable: the local ring map at the generic point is a formally unramified, essentially
finite type map of fields. -/
theorem isSeparable_functionFieldMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (g : X ⟶ Y)
    [FormallyUnramified g] [LocallyOfFiniteType g] (hg : g (genericPoint X) = genericPoint Y) :
    letI := (g.functionFieldMap hg).hom.toAlgebra
    Algebra.IsSeparable Y.functionField X.functionField := by
  suffices H : ∀ (y : Y) (h : g (genericPoint X) = y), IsField (Y.presheaf.stalk y) →
      ∀ φ : Y.presheaf.stalk y ⟶ X.functionField,
        φ = Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫ g.stalkMap (genericPoint X) →
        letI := φ.hom.toAlgebra
        Algebra.IsSeparable (Y.presheaf.stalk y) X.functionField from
    H _ hg (Field.toIsField Y.functionField) _ rfl
  rintro y rfl hfield φ hφ
  rw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] at hφ
  subst hφ
  let := hfield.toField
  let := (g.stalkMap (genericPoint X)).hom.toAlgebra
  have : Algebra.FormallyUnramified (Y.presheaf.stalk (g (genericPoint X))) X.functionField := by
    rw [← RingHom.formallyUnramified_algebraMap]
    exact FormallyUnramified.stalkMap g _
  have : Algebra.EssFiniteType (Y.presheaf.stalk (g (genericPoint X))) X.functionField := by
    rw [← RingHom.essFiniteType_algebraMap]
    exact LocallyOfFiniteType.stalkMap g _
  exact Algebra.FormallyUnramified.isSeparable _ _

/-- **A connected cover of `𝔾_m` split at both ends is trivial.** Over an algebraically closed
field `κ`, a connected finite étale cover `P` of `𝔾_m` which is split at `0` and at `∞`
(`IsSplitCoverAt`) has structure morphism `P.obj.hom` an isomorphism. The normalization of `ℙ¹` in
`P` is a smooth proper connected curve all of whose closed points have ramification index `1`
over `ℙ¹`, so it has degree one by the Riemann–Hurwitz formula
(`finrank_eq_one_of_forall_ramificationIndex_eq_one`). -/
theorem isIso_of_isSplitCoverAt (κ : Type u) [Field κ] [IsAlgClosed κ]
    (P : (gmOpen κ : Scheme.{u}).FiniteEtale)
    (hP : PreGaloisCategory.IsConnected P) (h0 : IsSplitCoverAt κ .zero P)
    (hinf : IsSplitCoverAt κ .infinity P) : IsIso P.obj.hom := by
  have : IsFinite P.obj.hom := P.property
  have : Etale P.obj.hom := P.obj.prop
  have : ConnectedSpace P.obj.left := Scheme.FiniteEtale.connectedSpace_of_isConnected P
  have : ConnectedSpace ((𝟭 Scheme).obj P.obj.left) := ‹ConnectedSpace P.obj.left›
  let kV : (gmOpen κ : Scheme.{u}) ⟶ ProjectiveLine (Spec (.of κ)) :=
    (gmOpen κ).ι ≫ ProjectiveLine.affineChart (Spec (.of κ))
  have : IsLocallyNoetherian (ProjectiveLine (Spec (.of κ))) :=
    LocallyOfFiniteType.isLocallyNoetherian (ProjectiveLine (Spec (.of κ)) ↘ Spec (.of κ))
  have : QuasiCompact kV := inferInstance
  have hV : ∀ v : (gmOpen κ : Scheme.{u}),
      IsIntegrallyClosed ((gmOpen κ : Scheme).presheaf.stalk v) :=
    fun v ↦ IsRegular.isIntegrallyClosed_stalk v
  obtain ⟨hPint, -, hj, hfin, hYint, hYst, hrange⟩ := Scheme.normalization_comp_of_finite_etale
    (ProjectiveLine (Spec (.of κ)) ↘ Spec (.of κ)) kV hV P.obj.hom
  have : IsIntegral P.obj.left := hPint
  set Y := (P.obj.hom ≫ kV).normalization
  set f := (P.obj.hom ≫ kV).fromNormalization
  set j := (P.obj.hom ≫ kV).toNormalization
  have hjf : j ≫ f = P.obj.hom ≫ kV := Scheme.Hom.toNormalization_fromNormalization _
  let : Y.Over (Spec (.of κ)) := ⟨f ≫ (ProjectiveLine (Spec (.of κ)) ↘ Spec (.of κ))⟩
  have : f.IsOver (Spec (.of κ)) := ⟨rfl⟩
  have hpk : (P.obj.hom ≫ kV) (genericPoint P.obj.left) =
      genericPoint (ProjectiveLine (Spec (.of κ))) := by
    obtain ⟨x, hx, hfx⟩ := Flat.generalizingMap (P.obj.hom ≫ kV)
      (genericPoint_specializes ((P.obj.hom ≫ kV) (genericPoint P.obj.left)))
    obtain rfl : x = genericPoint P.obj.left := (hx.antisymm (genericPoint_specializes x)).eq
    exact hfx
  have hgen : f (genericPoint Y) = genericPoint (ProjectiveLine (Spec (.of κ))) := by
    rw [← genericPoint_eq_of_isOpenImmersion j, ← Scheme.Hom.comp_apply, hjf]
    exact hpk
  have : FormallyUnramified (j ≫ f) := by rw [hjf]; infer_instance
  have : LocallyOfFiniteType (j ≫ f) := by rw [hjf]; infer_instance
  have hsep : letI := (f.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable (ProjectiveLine (Spec (.of κ))).functionField Y.functionField := by
    have hjgen' := genericPoint_eq_of_isOpenImmersion j
    have hg' : (j ≫ f) (genericPoint _) = genericPoint (ProjectiveLine (Spec (.of κ))) := by
      rw [Scheme.Hom.comp_apply, hjgen', hgen]
    have hs := isSeparable_functionFieldMap (j ≫ f) hg'
    let := (f.functionFieldMap hgen).hom.toAlgebra
    let := ((j ≫ f).functionFieldMap hg').hom.toAlgebra
    refine Algebra.IsSeparable.of_algHom (f :=
      ({ toRingHom := (j.functionFieldMap hjgen').hom, commutes' := fun k ↦ ?_ } :
        Y.functionField →ₐ[(ProjectiveLine (Spec (.of κ))).functionField] _))
    change (j.functionFieldMap hjgen').hom ((f.functionFieldMap hgen).hom k) =
      ((j ≫ f).functionFieldMap hg').hom k
    rw [functionFieldMap_comp j f hjgen' hgen]
    rfl
  obtain ⟨-, -, hproper, -, -⟩ := ProjectiveSpace.isConnectedCurve_smooth_proper_genus_zero κ
  have : IsProper (Y ↘ Spec (.of κ)) := by
    change IsProper (f ≫ (ProjectiveLine (Spec (.of κ)) ↘ Spec (.of κ)))
    infer_instance
  have : LocallyOfFiniteType (Y ↘ Spec (.of κ)) := by
    change LocallyOfFiniteType (f ≫ (ProjectiveLine (Spec (.of κ)) ↘ Spec (.of κ)))
    infer_instance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of κ)) := by
    have : SmoothOfRelativeDimension 1
        (P.obj.hom ≫ kV ≫ (ProjectiveLine (Spec (.of κ)) ↘ Spec (.of κ))) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + (0 + 1)) _)
    have : Nonempty P.obj.left := ⟨genericPoint _⟩
    have hdimP : topologicalKrullDim P.obj.left = 1 := by
      exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (P.obj.hom ≫ kV ≫ (ProjectiveLine (Spec (.of κ)) ↘ Spec (.of κ))) 1
    have hPY : topologicalKrullDim P.obj.left ≤ topologicalKrullDim Y :=
      j.isOpenEmbedding.isInducing.topologicalKrullDim_le
    have hdense : Dense (j.opensRange : Set Y) :=
      j.opensRange.isOpen.dense ⟨j (genericPoint _), ⟨_, rfl⟩⟩
    have hYU := topologicalKrullDim_le_of_dense (Y ↘ Spec (.of κ)) j.opensRange hdense
    have hUP : topologicalKrullDim j.opensRange = topologicalKrullDim P.obj.left :=
      ((Scheme.homeoOfIso j.isoOpensRange).isHomeomorph.topologicalKrullDim_eq).symm
    refine smoothOfRelativeDimension_one_of_isIntegrallyClosed_stalk (Y ↘ Spec (.of κ))
      (fun y ↦ ⟨inferInstance, hYst y⟩) ?_
    rw [hUP] at hYU
    exact le_antisymm (hYU.trans hdimP.le) (hdimP ▸ hPY)
  have : ConnectedSpace Y := inferInstance
  have : GeometricallyConnected (Y ↘ Spec (.of κ)) :=
    GeometricallyConnected.of_connectedSpace_of_isSepClosed _
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of κ))
  have he : ∀ y : closedPoints Y, f.ramificationIndex y.1 = 1 := by
    rintro ⟨y, hy⟩
    by_cases hyj : y ∈ Set.range j.base
    · obtain ⟨c, rfl⟩ := hyj
      exact ramificationIndex_eq_one_of_map_maximalIdeal_eq κ f (j c) hy
        (Scheme.Hom.map_maximalIdeal_stalkMap_of_isOpenImmersion_comp j f c)
    · have hfy : f y ∉ Set.range kV.base := by
        intro h
        apply hyj
        rw [hrange]
        exact h
      rcases mem_range_or_eq_endProjectivePoint κ (f y) with h | h | h
      · exact absurd h hfy
      · exact ramificationIndex_eq_one_of_forall_algHom_mem_endField κ f hgen hsep y hy .zero h
          (forall_algHom_mem_range_of_isSplitCoverAt κ .zero (Or.inl rfl) P h0 f hgen j hjf)
      · exact ramificationIndex_eq_one_of_forall_algHom_mem_endField κ f hgen hsep y hy .infinity h
          (forall_algHom_mem_range_of_isSplitCoverAt κ .infinity (Or.inr rfl) P hinf f hgen j hjf)
  have h1 := finrank_eq_one_of_forall_ramificationIndex_eq_one κ Y f hgen hsep he
  -- the map of function fields of `f` is bijective
  let := (f.functionFieldMap hgen).hom.toAlgebra
  have hfbij : Function.Bijective (f.functionFieldMap hgen).hom :=
    Module.Free.bijective_algebraMap_of_finrank_eq_one h1
  -- transport to `p` through the square `j ≫ f = p ≫ kV`
  have hjgen := genericPoint_eq_of_isOpenImmersion j
  have : IsIntegral ((Functor.fromPUnit (gmOpen κ : Scheme.{u})).obj P.obj.right) :=
    inferInstanceAs (IsIntegral (gmOpen κ : Scheme.{u}))
  have : IsAffine ((Functor.fromPUnit (gmOpen κ : Scheme.{u})).obj P.obj.right) :=
    inferInstanceAs (IsAffine (gmOpen κ : Scheme.{u}))
  have hkVgen : kV (genericPoint (gmOpen κ : Scheme.{u})) =
      genericPoint (ProjectiveLine (Spec (.of κ))) := genericPoint_eq_of_isOpenImmersion kV
  have hpgen : P.obj.hom (genericPoint P.obj.left) = genericPoint (gmOpen κ : Scheme.{u}) := by
    apply kV.isOpenEmbedding.injective
    rw [hkVgen, ← Scheme.Hom.comp_apply]
    exact hpk
  have hcongr : ∀ (g g' : P.obj.left ⟶ ProjectiveLine (Spec (.of κ))) (h : g = g')
      (hg : g (genericPoint _) = genericPoint _) (hg' : g' (genericPoint _) = genericPoint _),
      g.functionFieldMap hg = g'.functionFieldMap hg' := by
    rintro _ _ rfl _ _
    rfl
  have hsq := (functionFieldMap_comp j f hjgen hgen).symm.trans
    ((hcongr _ _ hjf _ _).trans (functionFieldMap_comp P.obj.hom kV hpgen hkVgen))
  have hsurj : Function.Surjective (P.obj.hom.functionFieldMap hpgen).hom := by
    have h2 : Function.Surjective
        ((j.functionFieldMap hjgen).hom ∘ (f.functionFieldMap hgen).hom) :=
      (functionFieldMap_bijective_of_isOpenImmersion j).2.comp hfbij.2
    have h3 : (j.functionFieldMap hjgen).hom ∘ (f.functionFieldMap hgen).hom =
        (P.obj.hom.functionFieldMap hpgen).hom ∘ (kV.functionFieldMap hkVgen).hom := by
      have := congrArg (fun φ ↦ (φ.hom : _ → _)) hsq
      simpa only [CommRingCat.hom_comp, RingHom.coe_comp] using this
    rw [h3] at h2
    exact Function.Surjective.of_comp h2
  -- `Γ(𝔾_m)` is integrally closed: a Dedekind domain
  have hdimG : ringKrullDim Γ((gmOpen κ : Scheme.{u}), ⊤) ≤ 1 := by
    have : SmoothOfRelativeDimension 1 (kV ≫ (ProjectiveLine (Spec (.of κ)) ↘ Spec (.of κ))) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)
    rw [← topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen (isAffineOpen_top _) rfl]
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
      (kV ≫ (ProjectiveLine (Spec (.of κ)) ↘ Spec (.of κ))) 1
  have : Nonempty (⊤ : (gmOpen κ : Scheme.{u}).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have : IsDedekindDomain Γ((gmOpen κ : Scheme.{u}), ⊤) :=
    isDedekindDomain_of_isAffineOpen_of_isIntegrallyClosed_stalk (isAffineOpen_top _) hV hdimG
  have : IsIntegrallyClosed Γ((Functor.fromPUnit (gmOpen κ : Scheme.{u})).obj P.obj.right, ⊤) :=
    inferInstanceAs (IsIntegrallyClosed Γ((gmOpen κ : Scheme.{u}), ⊤))
  have : IsAffine ((𝟭 Scheme).obj P.obj.left) := inferInstanceAs (IsAffine P.obj.left)
  exact isIso_of_functionFieldMap_surjective P.obj.hom hpgen hsurj

end Langlands.Henniart.Laumon
