import Langlands.Stabilization.Ordinary.Spectral.LeviTransport

/-! Principal support and stability of the proper Levi expansion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

open MeasureTheory Langlands.Endoscopy.Global
open scoped Classical NNReal

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantInduction

open DiscreteInduction

universe a b c w r m z

variable {F : Type} [Field F] [NumberField F]

namespace Site

/-- The elliptic classes of a quasisplit Levi, and the two conclusions
of Local Theorem 2′(b) on its weighted forms at a common level. -/
structure PrincipalRows (X : Site.{a,b,c} F) (Y : SpectralRows.{w,r}) where
  S : Setting F
  quasi : S.G.toMultipleGroup.IsQuasiSplit
  label : Y.data.Datum ≃ S.EellOutside X.level.V
  rep : ∀ d, S.RealizedRepresentative (label d).toEell
  principal : Y.data.Datum
  self : (rep principal).datum.IsPrincipal
  weight : ∀ d, Y.data.weight d = (S.iota (label d).toEell : ℂ)
  unit : ∀ e, IsSelf S e → S.iota e = 1
  form : ∀ d, Y.data.Index d → X.Test →ₗ[ℂ] ℂ
  off : ∀ d, ¬ (rep d).datum.IsPrincipal → ∀ φ, form d φ = 0
  stable : ∀ d, (rep d).datum.IsPrincipal → ∀ φ, X.model.unstable ≤ LinearMap.ker (form d φ)

namespace PrincipalRows

variable {X : Site.{a,b,c} F} {Y : SpectralRows.{w,r}} (P : X.PrincipalRows Y)

theorem isSelf (d : Y.data.Datum) (h : (P.rep d).datum.IsPrincipal) :
    IsSelf P.S (P.label d).toEell :=
  (isSelf_iff _ (P.rep d)).mpr ⟨P.quasi, h⟩

theorem unique {d : Y.data.Datum} (h : (P.rep d).datum.IsPrincipal) : d = P.principal := by
  apply P.label.injective
  apply Setting.EellOutside.toEell_injective
  obtain ⟨_, _, hd⟩ := P.isSelf d h
  obtain ⟨_, _, hp⟩ := P.isSelf _ P.self
  exact hd.trans hp.symm

theorem unit_weight : Y.data.weight P.principal = 1 := by
  rw [P.weight, P.unit _ (P.isSelf _ P.self), Rat.cast_one]

def values (f : X.Test) : Y.Values := fun d φ => P.form d φ f

def integral (f : X.Test) : ℂ :=
  ∫ φ, Y.data.coeff P.principal φ * P.form P.principal φ f ∂Y.μ P.principal

theorem evaluate (f : X.Test) : Y.evaluate (P.values f) = P.integral f := by
  unfold SpectralRows.evaluate
  rw [finsum_eq_single _ P.principal]
  · rw [P.unit_weight, one_mul]
    rfl
  · intro d hd
    have hn : ¬ (P.rep d).datum.IsPrincipal := fun h => hd (P.unique h)
    simp [values, P.off d hn]

theorem zero {f : X.Test} (hf : f ∈ X.model.unstable) : P.integral f = 0 := by
  have h : ∀ φ, P.form P.principal φ f = 0 :=
    fun φ => LinearMap.mem_ker.mp (P.stable _ P.self φ hf)
  simp [integral, h]

theorem integrable {f : X.Test} (h : Y.Absolute (P.values f)) :
    Integrable (fun φ => Y.data.coeff P.principal φ * P.form P.principal φ f)
      (Y.μ P.principal) := h P.principal

end PrincipalRows

/-- The stable sum at one test. The row spaces may be chosen separately
at each test, even though each local form acts on the entire test space. -/
structure StableExpansion (X : Site.{a,b,c} F) (f : X.Test) (x : ℂ) where
  Levi : Type m
  finite : Finite Levi
  ratio : Levi → ℂ
  rows : Levi → SpectralRows.{w,r}
  principal : ∀ j, X.PrincipalRows (rows j)
  expansion : x = ∑ᶠ j, ratio j * (rows j).evaluate ((principal j).values f)

namespace StableExpansion

variable {X : Site.{a,b,c} F} {f : X.Test} {x : ℂ} (E : X.StableExpansion.{a,b,c,w,r,m} f x)

theorem principal_sum : x = ∑ᶠ j, E.ratio j * (E.principal j).integral f :=
  E.expansion.trans (finsum_congr fun j => congrArg (E.ratio j * ·) ((E.principal j).evaluate f))

include E in
theorem zero (hf : f ∈ X.model.unstable) : x = 0 := by
  rw [E.principal_sum]
  exact finsum_eq_zero_of_forall_eq_zero fun j => by rw [(E.principal j).zero hf, mul_zero]

end StableExpansion
end Site

namespace Diagram

variable {ι : Type z} {A : Diagram.{a,b,c,z} F ι}

/-- Use stable expansions on the immediate targets at their shifted
radii to justify matching for the next proper sum. -/
theorem Series.lowerNull_of_expansion (B : A.Series) (i : ι) (t : ℝ≥0)
    (H : ∀ e f, Nonempty ((A.site (A.next i e)).StableExpansion.{a,b,c,w,r,m} f
      (B.stable (A.next i e) (A.link i e).target_quasi (t + (A.link i e).shift) f))) :
    B.LowerNull i t := by
  intro e f hf
  obtain ⟨E⟩ := H e f
  exact LinearMap.mem_ker.mpr (E.zero hf)

theorem lowerNull_weighted (U : A.Tuples) (i : ι) (t : ℝ≥0)
    (H : ∀ e f, Nonempty ((A.site (A.next i e)).StableExpansion.{a,b,c,w,r,m} f
      (A.stable (A.next i e) (A.link i e).target_quasi (some (t + (A.link i e).shift : ℝ≥0)) f -
       (A.unitarySeries U).stable (A.next i e) (A.link i e).target_quasi
         (t + (A.link i e).shift) f))) :
    (A.invariantSeries.difference (A.unitarySeries U)).LowerNull i t := by
  refine Series.lowerNull_of_expansion _ _ _ (fun e f => ?_)
  simp only [Series.stable, Series.residual_difference, invariantSeries_residual, LinearMap.sub_apply]
  exact H e f

end Diagram
end Langlands.Stabilization.Ordinary.Spectral.InvariantInduction
