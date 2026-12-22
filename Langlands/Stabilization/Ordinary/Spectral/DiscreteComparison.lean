import Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

/-! Testing the recursive discrete identities at finite sets of places. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram

open AdelicDiscrete DiscreteCoverage

universe w u
variable {F : Type} [Field F] [NumberField F] {ι : Type u} (A : Diagram.{w,u} F ι)

/-- The difference in the first comparison of discrete traces, summed over
infinitesimal characters at a fixed radius. -/
def differenceAt (i : ι) (t : ℝ) (M : (A.site i).data.Level) (f : M.Tests) : ℂ :=
  A.endoscopic i t (extend M f) - discreteAt (A.site i).data M t f

/-- Restriction of the quasisplit subtraction to a finite set of places. -/
def stableAt (i : ι) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (M : (A.site i).data.Level) (f : M.Tests) : ℂ :=
  A.stable i hq t (extend M f)

theorem stableAt_eq (i : ι) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (M : (A.site i).data.Level) (f : M.Tests) :
    A.stableAt i hq t M f = discreteAt (A.site i).data M t f - A.proper i t (extend M f) := by
  rw [stableAt, stable, A.residual_eq, LinearMap.sub_apply]
  rfl

theorem differenceAt_quasi (i : ι) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (M : (A.site i).data.Level) (f : M.Tests) : A.differenceAt i t M f = 0 := by
  rw [differenceAt, A.endoscopic_quasi i hq, sub_eq_zero]
  rfl

/-- The lower-group condition can be tested on the individual target tensors. -/
theorem lowerNull_iff (i : ι) (t : ℝ) :
    A.LowerNull i t ↔ ∀ c j g, (A.link i c).levels.Null j g →
      A.stableAt (A.next i c) (A.link i c).target_quasi (t + (A.link i c).shift)
        ((A.link i c).levels.targetLevel j) (((A.link i c).levels.target j).atLevel g) = 0 := by
  unfold LowerNull
  exact forall_congr' fun c => (A.link i c).levels.kernel_le_iff _

theorem lowerNull_iff_discrete (i : ι) (t : ℝ) :
    A.LowerNull i t ↔ ∀ c j g, (A.link i c).levels.Null j g →
      discreteAt (A.site (A.next i c)).data ((A.link i c).levels.targetLevel j)
          (t + (A.link i c).shift) (((A.link i c).levels.target j).atLevel g) =
        A.proper (A.next i c) (t + (A.link i c).shift) (((A.link i c).levels.target j).adelic g) := by
  rw [A.lowerNull_iff]
  refine forall_congr' fun c => forall_congr' fun j => forall_congr' fun g => imp_congr_right fun _ => ?_
  rw [A.stableAt_eq, sub_eq_zero]
  rfl

/-- It suffices to compare the two traces on refinements of the base level. -/
theorem endoscopic_eq_iff (i : ι) (t : ℝ) :
    A.endoscopic i t = (A.site i).ordinary t ↔
      ∀ M, Refines (A.site i).level M → ∀ f, A.differenceAt i t M f = 0 := by
  simp only [differenceAt, sub_eq_zero]
  exact AdelicDiscrete.eq_iff (A.site i).level ((A.site i).estimated t) _

/-- One may impose an additional finite set of places on the comparison. -/
theorem endoscopic_eq_iff_above (i : ι) (t : ℝ) (W : Finset (Place F)) :
    A.endoscopic i t = (A.site i).ordinary t ↔
      ∀ M, Refines (A.site i).level M → W ⊆ M.V → ∀ f, A.differenceAt i t M f = 0 := by
  constructor
  · exact fun h M r _ => (A.endoscopic_eq_iff i t).mp h M r
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨V, ⟨M, hM, r, f, rfl⟩, hw⟩ :=
      ((eventually_range (A.site i).level x).and (Filter.eventually_ge_atTop W)).exists
    exact sub_eq_zero.mp (h M r (hM.symm ▸ hw) f)

/-- The full weighted equality at a radius is equivalent to the finite-level
comparisons, including when the principal class contributes. -/
theorem weighted_iff_levels (i : ι)
    (hp : (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
      (A.site i).S.IsEllipticRelevant (A.site i).S.principal)
    (hi : ∀ c, IsSelf (A.site i).S c → (A.site i).S.iota c = 1)
    (t : ℝ) (W : Finset (Place F)) :
    (∀ x, HasSum (fun c => ((A.site i).S.iota c : ℂ) * A.evaluation i t x c)
      ((A.site i).ordinary t x)) ↔
      ∀ M, Refines (A.site i).level M → W ⊆ M.V → ∀ f, A.differenceAt i t M f = 0 := by
  rw [← A.endoscopic_eq_iff_above]
  constructor
  · exact fun h => LinearMap.ext fun x => (A.endoscopic_hasSum i hp hi t x).unique (h x)
  · intro h x
    rw [← h]
    exact A.endoscopic_hasSum i hp hi t x

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram
