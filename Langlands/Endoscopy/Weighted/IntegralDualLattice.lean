import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # A lattice criterion by extending integral coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Module Submodule MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The subgroup is the integer span of a basis of the whole real space. -/
def HasLatticeBasis (L : Submodule ℤ E) : Prop :=
  ∃ n : ℕ, ∃ b : Basis (Fin n) ℝ E, span ℤ (Set.range b) = L

namespace HasLatticeBasis
variable {L : Submodule ℤ E}

theorem of_extensions [Module.Finite ℤ L] (hs : span ℝ (L : Set E) = ⊤)
    (he : ∀ z : L →ₗ[ℤ] ℤ, ∃ f : E →ₗ[ℝ] ℝ, ∀ x : L, f x = (z x : ℝ)) :
    HasLatticeBasis L := by
  classical
  let : IsTorsionFree ℤ E := IsTorsionFree.trans ℝ
  obtain ⟨n, b⟩ : Σ n, Basis (Fin n) ℤ L := Module.basisOfFiniteTypeTorsionFree'
  let v : Fin n → E := fun i => b i
  have hi : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    obtain ⟨f, hf⟩ := he (b.coord i)
    have h := congrArg f ha
    simp only [map_sum, map_smul, map_zero, v, hf] at h
    simpa [Basis.coord_apply, Finsupp.single_apply] using h
  have hz : span ℤ (Set.range v) = L := by
    calc
      _ = span ℤ (L.subtype '' Set.range b) := by rw [← Set.range_comp]; rfl
      _ = (span ℤ (Set.range b)).map L.subtype := (map_span _ _).symm
      _ = L := by simp [b.span_eq]
  have hr : span ℝ (Set.range v) = ⊤ := by
    rw [← hz, span_span_of_tower] at hs
    exact hs
  refine ⟨n, Basis.mk hi hr.ge, ?_⟩
  simpa only [Basis.coe_mk] using hz

/-- Test a projected lattice by pulling the functionals back to its source. -/
theorem of_range {Y : Type*} [AddCommGroup Y] [Module.Finite ℤ Y] (p : Y →ₗ[ℤ] E)
    (hs : span ℝ (Set.range p) = ⊤)
    (he : ∀ z : Y →ₗ[ℤ] ℤ, (∀ y, p y = 0 → z y = 0) →
      ∃ f : E →ₗ[ℝ] ℝ, ∀ y, f (p y) = (z y : ℝ)) : HasLatticeBasis p.range := by
  apply of_extensions hs
  intro z
  obtain ⟨f, hf⟩ := he (z.comp p.rangeRestrict) (fun y hy => by
    have h : p.rangeRestrict y = 0 := Subtype.ext hy
    rw [LinearMap.comp_apply, h, map_zero])
  refine ⟨f, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := p.surjective_rangeRestrict x
  exact hf y

theorem discrete (h : HasLatticeBasis L) : DiscreteTopology L := by
  obtain ⟨n, b, rfl⟩ := h
  infer_instance

theorem countable (h : HasLatticeBasis L) : Countable L.toAddSubgroup := by
  obtain ⟨n, b, rfl⟩ := h
  exact inferInstanceAs (Countable ↥(span ℤ (Set.range b)))

theorem fundamentalDomain [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h : HasLatticeBasis L) (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    ∃ D : Set E, IsAddFundamentalDomain L.toAddSubgroup D μ ∧ μ.real D ≠ 0 := by
  obtain ⟨n, b, rfl⟩ := h
  refine ⟨ZSpan.fundamentalDomain b, ZSpan.isAddFundamentalDomain' b μ, ?_⟩
  rw [← ZLattice.covolume_eq_measure_fundamentalDomain _ μ (ZSpan.isAddFundamentalDomain b μ)]
  exact ZLattice.covolume_ne_zero _ μ

end HasLatticeBasis
end Langlands.Endoscopy.Weighted
