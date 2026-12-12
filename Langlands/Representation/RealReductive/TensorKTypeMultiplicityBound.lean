import Langlands.Representation.Archimedean.IntertwinerMultiplicity
import Langlands.Representation.RealReductive.GlobalCharacterProof
import Langlands.Representation.RealReductive.SingularTranslationAdmissibleLimit

/-! # Compact-type multiplicity bounds for tensoring images -/

noncomputable section

open Langlands.Archimedean MeasureTheory
open scoped Matrix

set_option autoImplicit false

universe u v w w'

namespace Langlands.RealReductive

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Tensoring by a finite-dimensional representation multiplies a linear
compact-type multiplicity bound by the dimension of that representation. -/
theorem HasKTypeMultiplicityBound.tensorFiniteDimensional
    {π : HilbertRepresentation.{v, w} G} {C : ℝ} (hC : HasKTypeMultiplicityBound R π C)
    (F : HilbertRepresentation.{v, w'} G) [FiniteDimensional ℂ F.Space] :
    HasKTypeMultiplicityBound R (F.tensorFiniteDimensional π) (C * Module.finrank ℂ F.Space) := by
  intro d τ hτ _
  let σ := F.finiteDimensionalMatrix
  let m := Module.finrank ℂ F.Space * d
  let e : Fin (Module.finrank ℂ F.Space) × Fin d ≃ Fin m :=
    (Fintype.equivFin _).trans (finCongr (by simp [m]))
  let τ' := contragredientKroneckerFin (σ.comp R.maximalCompact.subtype) τ e
  have hτ' : Continuous τ' :=
    continuous_contragredientKroneckerFin_of_continuous_inv _ _ _
      (F.continuous_finiteDimensionalMatrix.comp (continuous_inv.comp continuous_subtype_val)) hτ
  obtain ⟨hfin, hbound⟩ :=
    intertwiners_bound_of_irreducible π.action R.maximalCompact C hC m τ' hτ'
  let _ := hfin
  have hinj := tensorIntertwinerEmbedding_injective σ π.action R.maximalCompact τ e
  refine ⟨FiniteDimensional.of_injective _ hinj, ?_⟩
  calc
    _ ≤ (Module.finrank ℂ (intertwiners π.action R.maximalCompact m τ') : ℝ) := by
      exact_mod_cast LinearMap.finrank_le_finrank_of_injective hinj
    _ ≤ C * m := hbound
    _ = _ := by rw [show (m : ℝ) = (Module.finrank ℂ F.Space : ℝ) * d by simp [m], mul_assoc]

/-- An injective compact intertwiner between the Harish-Chandra modules of
admissible Hilbert actions passes a multiplicity bound to its source. -/
theorem HasKTypeMultiplicityBound.of_injectiveHarishChandraIntertwiner
    {δ : HilbertRepresentation.{v, w} G} {π : HilbertRepresentation.{v, w'} G} {C : ℝ}
    (hC : HasKTypeMultiplicityBound R π C) (hadm : IsAdmissibleLC δ.action R.maximalCompact)
    {i : harishChandraSpace R δ.toFrechet →ₗ[ℂ] harishChandraSpace R π.toFrechet}
    (hi : ∀ k x, i (harishChandraKAction R δ.toFrechet k x) =
      harishChandraKAction R π.toFrechet k (i x)) (hinj : Function.Injective i) :
    HasKTypeMultiplicityBound R δ C := by
  intro d τ hτ hirr
  let K := R.maximalCompact
  let S := harishChandraSpace R δ.toFrechet
  let A := intertwiners δ.action K d τ
  let B := intertwiners π.action K d τ
  have hrange (f : A) (y : Fin d → ℂ) : f.val y ∈ S := by
    let f' : (Fin d → ℂ) →ₗ[ℂ] δ.toFrechet.Space := f.val
    change f' y ∈ harishChandraSpace R δ.toFrechet
    rw [harishChandraSpace_eq_kFiniteVectors R δ.toFrechet hadm, mem_kFiniteVectors_iff]
    refine Submodule.finiteDimensional_of_le (S₂ := f'.range)
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨τ k *ᵥ y, f.property k y⟩
  let lift : A →ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] S) :=
    { toFun := fun f => f.val.codRestrict S (hrange f)
      map_add' := fun f g => LinearMap.ext fun y => Subtype.ext (rfl :
        (f.val + g.val) y = f.val y + g.val y)
      map_smul' := fun c f => LinearMap.ext fun y => Subtype.ext (rfl :
        (c • f.val) y = c • f.val y) }
  let j := (harishChandraSpace R π.toFrechet).subtype.comp i
  let J : A →ₗ[ℂ] B := ((LinearMap.llcomp ℂ _ _ _ j).comp lift).codRestrict B (fun f k y => by
    have h : lift f (τ k *ᵥ y) = harishChandraKAction R δ.toFrechet k (lift f y) :=
      Subtype.ext (f.property k y)
    change (i (lift f (τ k *ᵥ y))).val = π.action (k : G) (i (lift f y)).val
    rw [h, hi]
    rfl)
  have hJ : Function.Injective J := by
    intro f g h
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    have hval : (i (lift f y) : π.toFrechet.Space) = (i (lift g y) : π.toFrechet.Space) :=
      congrArg (fun q : B => q.val y) h
    exact congrArg Subtype.val (hinj (Subtype.val_injective hval))
  obtain ⟨hfin, hbound⟩ := hC d τ hτ hirr
  let : FiniteDimensional ℂ B := hfin
  refine ⟨FiniteDimensional.of_injective J hJ, le_trans ?_ hbound⟩
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective hJ

namespace RealReductiveGroup

variable {π F δ : HilbertRepresentation.{v, w} G}
  {C : ℝ} {χ : R.envelopingCenter → ℂ} [FiniteDimensional ℂ F.Space]

/-- An admissible Hilbert tensoring image inherits the tensor product's
compact-type multiplicity bound. -/
theorem IsAdmissibleHilbertTensoringImage.hasKTypeMultiplicityBound
    (h : R.IsAdmissibleHilbertTensoringImage π F δ χ)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (hC : HasKTypeMultiplicityBound R π C) :
    HasKTypeMultiplicityBound R δ (C * Module.finrank ℂ F.Space) := by
  obtain ⟨hadmδ, i, hinj, hiK, _, _⟩ := h
  let hπ := isHarishChandraModuleOf_harishChandra R π.toFrechet
  let hF := isHarishChandraModuleOf_harishChandra R F.toFrechet
  let e := tensorHarishChandraEquiv hπ hF hadm
  exact (hC.tensorFiniteDimensional F).of_injectiveHarishChandraIntertwiner hadmδ
    (i := e.toLinearMap.comp i)
    (fun k x => (congrArg e (hiK k x)).trans (tensorHarishChandraEquiv_compact hπ hF hadm k (i x)))
    (e.injective.comp hinj)

/-- The trace of the full admissible Hilbert tensoring image defines a
character distribution whenever the seed has a compact-type multiplicity bound. -/
theorem IsAdmissibleHilbertTensoringImage.hasGlobalCharacter
    (h : R.IsAdmissibleHilbertTensoringImage π F δ χ) (hR : R.IsInnerType)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (hC : HasKTypeMultiplicityBound R π C)
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure G) [μ.IsHaarMeasure] (μ₀ : Measure R.zeroGroup) [μ₀.IsHaarMeasure] :
    HasGlobalCharacter R δ μ :=
  (globalCharacter A G R hR δ _ h.1 (h.hasKTypeMultiplicityBound hadm hC) μ μ₀).1

end RealReductiveGroup

end Langlands.RealReductive
