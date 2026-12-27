import Langlands.Endoscopy.GeometricTransfer.ArchFiberPartition
import Langlands.Endoscopy.GeometricTransfer.ChamberModel

/-! # Finite expansions in jet coordinates of supported distributions -/

noncomputable section
open Set
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital
universe u v w b t
variable {A : ArchOrbital.{u,v,w}} {S : Set A.X}

namespace Coefficients
variable (J : Coefficients.{u,v,w,t} A S)

/-- Read an individual jet coordinate on the original test quotient. -/
def form (i : J.Index) : A.Q →L[ℂ] ℂ :=
  (A.supportedEquiv S ((ContinuousLinearMap.proj i).comp J.read)).val

theorem form_apply (i : J.Index) (x : A.Q) : J.form i x = J.read (A.localize S x) i := rfl

theorem form_mem (i : J.Index) : J.form i ∈ A.supported S :=
  (A.supportedEquiv S ((ContinuousLinearMap.proj i).comp J.read)).property

/-- The algebraic span suffices, including when there are infinitely many coordinates. -/
theorem span_form : Submodule.span ℂ (range J.form) = A.supported S := by
  let c (i : J.Index) := (ContinuousLinearMap.proj i).comp J.read
  let L := (A.supported S).subtype.comp (A.supportedEquiv S).toLinearMap
  have hc : Submodule.span ℂ (range c) = ⊤ :=
    JetDual.span_of_injective J.model.realized c J.closed.injective
  have h := congrArg (Submodule.map L) hc
  rw [Submodule.map_span, ← range_comp, Submodule.map_top, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, Submodule.range_subtype] at h
  exact h

theorem expansion (d : A.supported S) :
    ∃ c : J.Index →₀ ℂ, (c.sum fun i a => a • J.form i) = d.val := by
  rw [← Finsupp.mem_span_range_iff_exists_finsupp, J.span_form]
  exact d.property

/-- Each distribution is determined by finitely many coordinates up to some order. -/
theorem bounded (order : J.Index → ℕ) (d : A.supported S) :
    ∃ N : ℕ, ∀ x : A.Q, (∀ i, order i ≤ N → J.form i x = 0) → d.val x = 0 := by
  obtain ⟨c, hc⟩ := J.expansion d
  refine ⟨c.support.sup order, fun x hx => ?_⟩
  rw [← hc, Finsupp.sum, sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [smul_apply, hx i (Finset.le_sup hi), smul_zero]

/-- Check support of a transpose on the jet coordinates alone. -/
theorem pull_iff {B : ArchOrbital.{u,v,w}} (T : Set B.X) (L : B.Q →L[ℂ] A.Q) :
    (∀ d : A.supported S, d.val.comp L ∈ B.supported T) ↔
      ∀ i, (J.form i).comp L ∈ B.supported T := by
  constructor
  · exact fun h i => h ⟨_, J.form_mem i⟩
  · intro h d
    have hle : A.supported S ≤ (B.supported T).comap (JetDual.pull L) := by
      rw [← J.span_form, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    exact hle d.property

end Coefficients

namespace GermPartition
variable {ι : Type b} [Fintype ι] {U : ι → Set A.X}
  (P : A.GermPartition S U) (J : ∀ i, Coefficients.{u,v,w,t} A (U i))

theorem coefficients_form (i : ι) (j : (J i).Index) :
    (P.coefficients J).form ⟨i, j⟩ = (J i).form j := rfl

include P in
theorem span_piece_forms :
    Submodule.span ℂ (range fun p : Σ i, (J i).Index => (J p.1).form p.2) = A.supported S :=
  (P.coefficients J).span_form

include P in
theorem pull_iff {B : ArchOrbital.{u,v,w}} (T : Set B.X) (L : B.Q →L[ℂ] A.Q) :
    (∀ d : A.supported S, d.val.comp L ∈ B.supported T) ↔
      ∀ i j, ((J i).form j).comp L ∈ B.supported T := by
  rw [(P.coefficients J).pull_iff T L]
  exact ⟨fun h i j => h ⟨i, j⟩, fun h p => h p.1 p.2⟩

end GermPartition
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital
