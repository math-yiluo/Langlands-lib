import Langlands.Stabilization.Local.GoodExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # A Galois compositum and its relative degree bound -/

namespace Langlands.Stabilization.Local.GoodExtension

open IntermediateField
universe u

/-- For finite Galois extensions `E` and `K` of a number field `F`, a compositum `L`
of `K` and `E` over `F`: it is Galois over `K`, generated over `K` by the image of `E`,
and `[L : K] ≤ [E : F]`. -/
theorem compositum (F E K : Type u) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [Field K] [NumberField K] [Algebra F K] [IsGalois F K] :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
      (_ : Algebra E L) (_ : IsScalarTower F K L) (_ : IsScalarTower F E L) (_ : IsGalois K L),
      IntermediateField.adjoin K (Set.range (algebraMap E L)) = ⊤ ∧
      Module.finrank K L ≤ Module.finrank F E := by
  let i : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let j : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let Z := i.fieldRange ⊔ j.fieldRange
  let i' : K →ₐ[F] Z := i.codRestrict Z.toSubalgebra fun x =>
    (le_sup_left : i.fieldRange ≤ Z) (show i x ∈ i.fieldRange from ⟨x, rfl⟩)
  let j' : E →ₐ[F] Z := j.codRestrict Z.toSubalgebra fun x =>
    (le_sup_right : j.fieldRange ≤ Z) (show j x ∈ j.fieldRange from ⟨x, rfl⟩)
  let : Algebra K Z := i'.toRingHom.toAlgebra
  let : Algebra E Z := j'.toRingHom.toAlgebra
  have : IsScalarTower F K Z := IsScalarTower.of_algHom i'
  have : IsScalarTower F E Z := IsScalarTower.of_algHom j'
  have : FiniteDimensional F i.fieldRange :=
    Module.Finite.of_surjective i.equivFieldRange.toLinearMap i.equivFieldRange.surjective
  have : FiniteDimensional F j.fieldRange :=
    Module.Finite.of_surjective j.equivFieldRange.toLinearMap j.equivFieldRange.surjective
  let : NumberField Z := NumberField.of_module_finite F Z
  have : Normal F i.fieldRange := Normal.of_algEquiv i.equivFieldRange
  have : Normal F j.fieldRange := Normal.of_algEquiv j.equivFieldRange
  have : IsGalois F Z := by constructor
  refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, IsGalois.tower_top_of_isGalois F K Z, ?_, ?_⟩
  · let M := IntermediateField.adjoin K (Set.range (algebraMap E Z))
    have h : Z ≤ (M.restrictScalars F).map Z.val := by
      apply sup_le
      · rintro _ ⟨x, rfl⟩
        exact ⟨i' x, M.algebraMap_mem x, rfl⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨j' x, subset_adjoin K _ ⟨x, rfl⟩, rfl⟩
    refine top_unique fun x _ => ?_
    obtain ⟨y, hy, he⟩ := h x.property
    exact Z.val.injective (show Z.val y = Z.val x from he) ▸ (show y ∈ M from hy)
  · have hb := finrank_sup_le i.fieldRange j.fieldRange
    rw [← i.equivFieldRange.toLinearEquiv.finrank_eq,
      ← j.equivFieldRange.toLinearEquiv.finrank_eq] at hb
    apply Nat.le_of_mul_le_mul_left _ (Module.finrank_pos (R := F) (M := K))
    rw [Module.finrank_mul_finrank]
    exact hb

end Langlands.Stabilization.Local.GoodExtension
