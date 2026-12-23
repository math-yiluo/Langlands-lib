import Langlands.Endoscopy.GeometricTransfer.RayJet
import Langlands.Endoscopy.GeometricTransfer.ArchLocalization
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Distributions from one-sided orbital expansions -/

noncomputable section
open Filter Asymptotics
open scoped Topology ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

namespace RayJet
variable {f g : ℝ → ℂ}

theorem coeff_zero (hf : ContDiffAt ℝ ∞ f 0) (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = 0) :
    ∀ n, coeff f n = 0 := by
  apply (vanishing_iff hf).mpr
  intro n
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [he] with t ht
  rw [ht, norm_zero]
  exact mul_nonneg hc.le (norm_nonneg _)

theorem coeff_congr (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (he : f =ᶠ[𝓝[>] (0 : ℝ)] g) (n : ℕ) : coeff f n = coeff g n := by
  have h : coeff (f - g) n = 0 := coeff_zero (hf.sub hg) (by
    filter_upwards [he] with t ht
    exact sub_eq_zero.mpr ht) n
  rw [coeff, iteratedDeriv_sub (contDiffAt_infty.mp hf n) (contDiffAt_infty.mp hg n),
    smul_sub] at h
  exact sub_eq_zero.mp h

end RayJet

namespace ArchOrbital
open RayJet
universe u v w

/-- A regular direction with smooth extensions for all quotient tests. Only
the positive germ of the curve of regular points matters. -/
structure Ray (A : ArchOrbital.{u,v,w}) where
  point : ℝ → A.tests.Index
  extend : A.Q → ℝ → ℂ
  smooth : ∀ x, ContDiffAt ℝ ∞ (extend x) 0
  evaluates : ∀ x, ∀ᶠ t in 𝓝[>] (0 : ℝ), extend x t = A.tests.eval (point t) x
  continuous : ∀ n, Continuous (fun f => coeff (extend (A.proj f)) n)

namespace Ray
variable {A : ArchOrbital.{u,v,w}} {S : Set A.X} (R : A.Ray)

/-- Taylor coefficients give continuous linear functionals on the orbital quotient.
The extensions themselves need not have been chosen linearly. -/
def read (n : ℕ) : A.Q →L[ℂ] ℂ where
  toFun x := coeff (R.extend x) n
  map_add' x y := by
    refine (coeff_congr (R.smooth (x + y)) ((R.smooth x).add (R.smooth y)) ?_ n).trans ?_
    · filter_upwards [R.evaluates (x + y), R.evaluates x, R.evaluates y] with t ht hx hy
      rw [ht, map_add, hx, hy]
    · simp only [coeff, iteratedDeriv_fun_add (contDiffAt_infty.mp (R.smooth x) n)
        (contDiffAt_infty.mp (R.smooth y) n), smul_add]
  map_smul' c x := by
    refine (coeff_congr (R.smooth (c • x)) ((R.smooth x).const_smul c) ?_ n).trans ?_
    · filter_upwards [R.evaluates (c • x), R.evaluates x] with t ht hx
      rw [ht, map_smul, hx]
    · simp only [coeff, iteratedDeriv_fun_const_smul (contDiffAt_infty.mp (R.smooth x) n),
        RingHom.id_apply]
      exact smul_comm _ _ _
  cont := (A.continuous_iff _).mpr (R.continuous n)

theorem read_eq (R' : A.Ray) (he : R.point =ᶠ[𝓝[>] (0 : ℝ)] R'.point) (n : ℕ) :
    R.read n = R'.read n := by
  apply ContinuousLinearMap.ext
  intro x
  refine coeff_congr (R.smooth x) (R'.smooth x) ?_ n
  filter_upwards [he, R.evaluates x, R'.evaluates x] with t ht hx hy
  rw [hx, hy, ht]

/-- Approach to the given support as detected by orbital integrals. -/
def Over (S : Set A.X) : Prop :=
  ∀ f ∈ A.away S, ∀ᶠ t in 𝓝[>] (0 : ℝ), A.tests.orbital (R.point t) f = 0

theorem over_of_tendsto {L : Filter A.tests.Index} (h : A.Cutoffs S L)
    (ht : Tendsto R.point (𝓝[>] 0) L) : R.Over S :=
  fun f hf => ht.eventually (h.avoids f hf)

theorem supported (h : R.Over S) (n : ℕ) : R.read n ∈ A.supported S := by
  intro f hf
  refine coeff_zero (R.smooth (A.proj f)) ?_ n
  filter_upwards [R.evaluates (A.proj f), h f hf] with t ht hz
  exact ht.trans hz

def localRead (h : R.Over S) (n : ℕ) : A.Local S →L[ℂ] ℂ :=
  (A.supportedEquiv S).symm ⟨R.read n, R.supported h n⟩

theorem localRead_apply (h : R.Over S) (n : ℕ) (x : A.Q) :
    R.localRead h n (A.localize S x) = coeff (R.extend x) n := rfl

theorem flat (h : R.Over S) {x : A.Q} (hx : A.localize S x = 0) (n : ℕ) :
    coeff (R.extend x) n = 0 := by rw [← R.localRead_apply h, hx, map_zero]

variable {D : Type*} (rays : D → A.Ray) (h : ∀ d, (rays d).Over S)

/-- Read all orders in each direction. -/
def coordinates : A.Local S →L[ℂ] D × ℕ → ℂ :=
  ContinuousLinearMap.pi fun p => (rays p.1).localRead (h p.1) p.2

theorem coordinates_apply (x : A.Q) (d : D) (n : ℕ) :
    coordinates rays h (A.localize S x) (d, n) = coeff ((rays d).extend x) n := rfl

end Ray
end ArchOrbital
end Langlands.Endoscopy.GeometricTransfer
