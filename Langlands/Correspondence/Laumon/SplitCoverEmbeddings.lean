import Langlands.Correspondence.Laumon.FunctionFieldPoints
import Langlands.Correspondence.Laumon.SplitCovers
import WeilConjectures.AlgebraicGeometry.FiniteEtaleNormalizationRamification

/-!
# Embeddings of the function field of a split cover

For a finite étale cover `P` of `𝔾_m` split at an end `e ∈ {0, ∞}` (`IsSplitCoverAt`) and an
open immersion of `P` into an integral scheme `Y` over `ℙ¹`, every `κ(ℙ¹)`-embedding of `κ(Y)` into
`Ω̄` compatible with `endStalkHom κ e` takes values in the end field
(`forall_algHom_mem_range_of_isSplitCoverAt`): it is the function field embedding of a point of
`P` over `gmEndPoint κ e`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- The map of function fields of an open immersion of integral schemes is bijective. -/
theorem functionFieldMap_bijective_of_isOpenImmersion {P Y : Scheme.{u}} [IsIntegral P]
    [IsIntegral Y] (j : P ⟶ Y) [IsOpenImmersion j] :
    Function.Bijective (j.functionFieldMap (genericPoint_eq_of_isOpenImmersion j)).hom := by
  rw [Scheme.Hom.functionFieldMap, CommRingCat.hom_comp, RingHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (j.stalkMap (genericPoint P))).comp
    (Scheme.stalkSpecializes_bijective_of_eq (genericPoint_eq_of_isOpenImmersion j))

/-- A ring map out of the function field of an integral affine scheme whose values on global
sections lie in a subfield takes all its values there. -/
theorem mem_fieldRange_of_forall_germ {P : Scheme.{u}} [IsIntegral P] [IsAffine P] {Ω F : Type u}
    [Field Ω] [Field F] (ι : F →+* Ω) (β : P.functionField →+* Ω)
    (h : ∀ c : Γ(P, ⊤), β (P.presheaf.germ ⊤ (genericPoint P) trivial c) ∈ ι.fieldRange)
    (z : P.functionField) : β z ∈ ι.fieldRange := by
  have : Nonempty (⊤ : P.Opens) := ⟨⟨genericPoint P, trivial⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen P ⊤ (isAffineOpen_top P)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(P, ⊤)) z
  rw [map_div₀]
  exact div_mem (h a) (h b)

variable (κ : Type u) [Field κ]

/-- **Embeddings of the function field of a split cover take values in the end field.** Let `P`
be an integral finite étale cover of `𝔾_m` split at the end `e ∈ {0, ∞}`, embedded by an open
immersion `j` into an integral scheme `Y` with a morphism `f : Y ⟶ ℙ¹` restricting to `P → 𝔾_m`.
For every `κ(ℙ¹)`-algebra structure on `Ω̄` compatible with `endStalkHom κ e`, every
`κ(ℙ¹)`-embedding of `κ(Y)` into `Ω̄` takes values in the end field: it is the function field
embedding of a point of `P` over `gmEndPoint κ e`. -/
theorem forall_algHom_mem_range_of_isSplitCoverAt (e : FourierEnd)
    (he : e = .zero ∨ e = .infinity) (P : (gmOpen κ : Scheme.{u}).FiniteEtale)
    [IsIntegral P.obj.left] (hsplit : IsSplitCoverAt κ e P) {Y : Scheme.{u}} [IsIntegral Y]
    (f : Y ⟶ ProjectiveLine (Spec (.of κ)))
    (hgen : f (genericPoint Y) = genericPoint (ProjectiveLine (Spec (.of κ))))
    (j : P.obj.left ⟶ Y) [IsOpenImmersion j]
    (hjf : j ≫ f = P.obj.hom ≫ (gmOpen κ).ι ≫ ProjectiveLine.affineChart (Spec (.of κ))) :
    ∀ _alg : Algebra (ProjectiveLine (Spec (.of κ))).functionField
        (AlgebraicClosure (endGenericClosure κ)),
      (∀ a, algebraMap _ (AlgebraicClosure (endGenericClosure κ))
        (algebraMap _ (ProjectiveLine (Spec (.of κ))).functionField a) =
          algebraMap (endField κ) (AlgebraicClosure (endGenericClosure κ))
            (algebraMap (endRing κ) (endField κ) (endStalkHom κ e a))) →
      letI := (f.functionFieldMap hgen).hom.toAlgebra
      ∀ τ : Y.functionField →ₐ[(ProjectiveLine (Spec (.of κ))).functionField]
          AlgebraicClosure (endGenericClosure κ),
        ∀ b, τ b ∈ (algebraMap (endField κ) (AlgebraicClosure (endGenericClosure κ))).range := by
  intro alg hcompat
  let := (f.functionFieldMap hgen).hom.toAlgebra
  intro τ
  have hjgen := genericPoint_eq_of_isOpenImmersion j
  let ej := RingEquiv.ofBijective _ (functionFieldMap_bijective_of_isOpenImmersion j)
  let β : P.obj.left.functionField →+* AlgebraicClosure (endGenericClosure κ) :=
    (τ : Y.functionField →+* _).comp ej.symm.toRingHom
  have hβ : β.comp (j.functionFieldMap hjgen).hom = (τ : Y.functionField →+* _) := by
    ext z
    simp only [β, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    congr 1
    exact ej.symm_apply_apply z
  let xP := Spec.map (CommRingCat.ofHom β) ≫ P.obj.left.fromSpecStalk (genericPoint _)
  have hτK : (τ : Y.functionField →+* AlgebraicClosure (endGenericClosure κ)).comp
      (f.functionFieldMap hgen).hom =
      algebraMap (ProjectiveLine (Spec (.of κ))).functionField
        (AlgebraicClosure (endGenericClosure κ)) :=
    τ.comp_algebraMap
  have hx : xP ≫ P.obj.hom = gmEndPoint κ e := by
    rw [← cancel_mono ((gmOpen κ).ι ≫ ProjectiveLine.affineChart (Spec (.of κ)))]
    calc (xP ≫ P.obj.hom) ≫ (gmOpen κ).ι ≫ ProjectiveLine.affineChart (Spec (.of κ))
        = (Spec.map (CommRingCat.ofHom β) ≫ P.obj.left.fromSpecStalk (genericPoint _) ≫ j) ≫ f := by
          rw [Category.assoc, ← hjf]
          simp only [xP, Category.assoc]
      _ = (Spec.map (CommRingCat.ofHom (β.comp (j.functionFieldMap hjgen).hom)) ≫
            Y.fromSpecStalk (genericPoint Y)) ≫ f := by
          rw [specMap_comp_fromSpecStalk_genericPoint_comp j hjgen β]
      _ = Spec.map (CommRingCat.ofHom ((τ : Y.functionField →+*
            AlgebraicClosure (endGenericClosure κ)).comp (f.functionFieldMap hgen).hom)) ≫
            (ProjectiveLine (Spec (.of κ))).fromSpecStalk (genericPoint _) := by
          rw [hβ, Category.assoc, specMap_comp_fromSpecStalk_genericPoint_comp f hgen]
      _ = gmEndPoint κ e ≫ (gmOpen κ).ι ≫ ProjectiveLine.affineChart (Spec (.of κ)) := by
          rw [hτK, specMap_algebraMap_comp_fromSpecStalk_eq_gmEndPoint κ e he hcompat]
  let x := Scheme.FiniteEtale.fiberMk (gmEndPoint κ e) P xP hx
  have hval : ∀ c : Γ(P.obj.left, ⊤), β (P.obj.left.presheaf.germ ⊤ (genericPoint _) trivial c) ∈
      (algebraMap (endField κ) (AlgebraicClosure (endGenericClosure κ))).fieldRange := by
    intro c
    have := hsplit x c
    change (Scheme.pointRingHom (Spec.map (CommRingCat.ofHom β) ≫
      P.obj.left.fromSpecStalk (genericPoint _))).hom c ∈ _ at this
    rw [pointRingHom_specMap_comp_fromSpecStalk] at this
    obtain ⟨y, hy⟩ := this
    exact ⟨y, hy⟩
  intro b
  obtain ⟨y, hy⟩ := mem_fieldRange_of_forall_germ _ β hval (ej b)
  refine ⟨y, hy.trans ?_⟩
  simp only [β, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply]

end Langlands.Henniart.Laumon
