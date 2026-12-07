import Langlands.Shimura.Unitary.HarrisUnitaryCompactLaplacian
import Langlands.Shimura.Unitary.HarrisUnitaryCayleyChart
import Langlands.Analysis.VectorFieldWordAnalyticity

/-!
# Analyticity of matrix coefficients of Laplacian-finite vectors of the Harris norm-one group

Let `π` be a representation of the Harris norm-one group and `W` a subspace of vectors with
smooth orbit maps that is stable under all orbit derivatives `dπ(Y)`. If `w ∈ W` is annihilated
by a monic polynomial in the sum of squares `Δ = ∑_k dπ(X_k)²`, then for every continuous linear
functional `λ` the matrix coefficient `x ↦ λ(π(c(x)) w)` is real analytic on the Cayley chart
domain, where `c` is the Cayley parametrization. Consequently `t ↦ λ(π(exp(t Y)) w)` is real
analytic at `0`. See `HarrisUnitaryOrbitAnalyticity.md`.
-/

noncomputable section

open NormedSpace Set Filter
open scoped ContDiff Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Analysis

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "E" => harrisUnitaryExp n I d
local notation "Fc" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S))

variable {π : HarrisUnitaryGroup n I d →* (V →L[ℂ] V)} {W : Submodule ℂ V}
  (hdiff : ∀ w ∈ W,
    DifferentiableAt ℝ (fun Z : HarrisUnitaryLieModel n I d => π (harrisUnitaryExp n I d Z) w) 0)
  (hmem : ∀ (Y : HarrisUnitaryLieModel n I d), ∀ w ∈ W, harrisOrbitDerivative π Y w ∈ W)

/-- Matrix coefficients of vectors with smooth left-translated orbit maps are smooth on the
Cayley chart domain. -/
theorem contDiffOn_harrisCayleyPoint_apply {u : V}
    (hu : ∀ g : G, ContDiffAt ℝ ∞ (fun Y : S => π (E Y) (π g u)) 0) (l : V →L[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (fun x => l (π (harrisCayleyPoint n I d x) u)) (harrisCayleyDomain n I d) := by
  refine contDiffOn_comp_harrisCayleyPoint (f := fun g => l (π g u)) fun g => ?_
  have hfun : (fun Y : S => l (π (E Y * g) u)) =
      fun Y => (l.restrictScalars ℝ) (π (E Y) (π g u)) := by
    funext Y
    rw [map_mul]
    rfl
  simp only [hfun]
  exact (l.restrictScalars ℝ).contDiff.contDiffAt.comp 0 (hu g)

/-- The derivative of a Cayley matrix coefficient along the Cayley frame field of `X` is the
matrix coefficient of the orbit derivative `dπ(X) u`. -/
theorem fderiv_harrisCayleyPoint_apply_frame {u : V}
    (hu : ∀ g : G, ContDiffAt ℝ ∞ (fun Y : S => π (E Y) (π g u)) 0)
    (hdu : DifferentiableAt ℝ (fun Z : S => π (E Z) u) 0) (l : V →L[ℂ] ℂ)
    {x : Fc} (hx : x ∈ harrisCayleyDomain n I d) (X : S) :
    fderiv ℝ (fun y => l (π (harrisCayleyPoint n I d y) u)) x (harrisCayleyFrame n I d X x) =
      l (π (harrisCayleyPoint n I d x) (harrisOrbitDerivative π X u)) := by
  have hdx : DifferentiableAt ℝ (fun y => l (π (harrisCayleyPoint n I d y) u)) x :=
    ((contDiffOn_harrisCayleyPoint_apply hu l).differentiableOn (by simp) x hx).differentiableAt
      (isOpen_harrisCayleyDomain.mem_nhds hx)
  refine fderiv_comp_harrisCayleyPoint_frame (f := fun g => l (π g u)) hx X hdx ?_
  have h1 := hasDerivAt_harrisOrbitDerivative hdu X
  have h2 :=
    ((l.comp (π (harrisCayleyPoint n I d x))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h1
  have hfun : (fun t : ℝ => l (π (harrisCayleyPoint n I d x * E (t • X)) u)) =
      ((l.comp (π (harrisCayleyPoint n I d x))).restrictScalars ℝ) ∘
        (fun t : ℝ => π (E (t • X)) u) := by
    funext t
    rw [map_mul]
    rfl
  rw [hfun]
  exact h2

/-- **Analyticity on the Cayley chart.** If `w ∈ W` is annihilated by a monic polynomial in the
sum of squares `Δ`, then each matrix coefficient `x ↦ λ(π(c(x)) w)` is real analytic on the
Cayley chart domain. -/
theorem analyticOnNhd_harrisCayleyPoint_apply
    (hsm : ∀ u ∈ W, ∀ g : G, ContDiffAt ℝ ∞ (fun Y : S => π (E Y) (π g u)) 0)
    {p : Polynomial ℂ} (hp : p.Monic) {w : W}
    (hpw : Polynomial.aeval (harrisCompactLaplacian π W hdiff hmem) p w = 0)
    (l : V →L[ℂ] ℂ) :
    AnalyticOnNhd ℝ (fun x => l (π (harrisCayleyPoint n I d x) w))
      (harrisCayleyDomain n I d) := by
  classical
  let N := Fintype.card (I × Fin n × Fin n × Bool)
  let e : Fin N ≃ (I × Fin n × Fin n × Bool) := (Fintype.equivFin _).symm
  let X' : Fin N → S := fun a => harrisLieFrame n I d (e a)
  let B : Fin N → Module.End ℂ W := fun a => harrisOrbitDerivativeEnd π W hdiff hmem (X' a)
  have hΔ : harrisCompactLaplacian π W hdiff hmem = ∑ a, B a * B a :=
    (Equiv.sum_comp e (fun k => harrisOrbitDerivativeEnd π W hdiff hmem (harrisLieFrame n I d k) *
      harrisOrbitDerivativeEnd π W hdiff hmem (harrisLieFrame n I d k))).symm
  have hb : Submodule.span ℝ (range X') = ⊤ := by
    rw [show range X' = range (harrisLieFrame n I d) from
      e.surjective.range_comp (harrisLieFrame n I d)]
    exact span_harrisLieFrame
  let Gf : List (Fin N) → Fc → ℂ := fun l' x =>
    l (π (harrisCayleyPoint n I d x) (((l'.map B).prod w : W) : V))
  have hsm' (l' : List (Fin N)) :
      ∀ g : G, ContDiffAt ℝ ∞ (fun Y : S => π (E Y) (π g (((l'.map B).prod w : W) : V))) 0 :=
    hsm _ ((l'.map B).prod w).2
  have hdu (l' : List (Fin N)) :
      DifferentiableAt ℝ (fun Z : S => π (E Z) (((l'.map B).prod w : W) : V)) 0 :=
    hdiff _ ((l'.map B).prod w).2
  have key := analyticOnNhd_of_squareSum_polynomial (V := fun a => harrisCayleyFrame n I d (X' a))
    isOpen_harrisCayleyDomain
    (fun a => (analyticOnNhd_harrisCayleyFrame (X' a)).mono (subset_univ _))
    (fun x hx ξ hξ => harrisCayleyFrame_span hb hx ξ hξ) Gf
    (contDiffOn_harrisCayleyPoint_apply (hsm' []) l)
    (fun a l' x hx => by
      have h := fderiv_harrisCayleyPoint_apply_frame (hsm' l') (hdu l') l hx (X' a)
      simp only [Gf]
      rw [h]
      rfl)
    p.natDegree p.coeff (by rw [hp.coeff_natDegree]; exact one_ne_zero)
    (fun x hx => by
      let Lx : W →ₗ[ℂ] ℂ := (l.comp (π (harrisCayleyPoint n I d x))).toLinearMap.comp W.subtype
      have hG (l' : List (Fin N)) : Gf l' x = Lx ((l'.map B).prod w) := rfl
      have hz : Polynomial.aeval (∑ a, B a * B a) p w = 0 := hΔ ▸ hpw
      rw [Polynomial.aeval_eq_sum_range] at hz
      simp only [hG]
      calc ∑ j ∈ Finset.range (p.natDegree + 1),
            p.coeff j * ∑ i : Fin j → Fin N, Lx (((squareWord i).map B).prod w)
          = Lx ((∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (∑ a, B a * B a) ^ j) w) := by
            simp only [sum_mul_self_pow_eq_sum_squareWord]
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
        _ = 0 := by rw [hz, map_zero])
  exact key

/-- **Analyticity along one-parameter subgroups.** Under the hypotheses of
`analyticOnNhd_harrisCayleyPoint_apply`, `t ↦ λ(π(exp(t Y)) w)` is real analytic at `0`. -/
theorem analyticAt_harrisUnitaryExp_apply
    (hsm : ∀ u ∈ W, ∀ g : G, ContDiffAt ℝ ∞ (fun Y : S => π (E Y) (π g u)) 0)
    {p : Polynomial ℂ} (hp : p.Monic) {w : W}
    (hpw : Polynomial.aeval (harrisCompactLaplacian π W hdiff hmem) p w = 0)
    (l : V →L[ℂ] ℂ) (Y : S) :
    AnalyticAt ℝ (fun t : ℝ => l (π (E (t • Y)) w)) 0 := by
  obtain ⟨hA, h0, hev⟩ := analyticAt_harrisCayleyCoord_exp (n := n) (I := I) (d := d) Y
  have hF := analyticOnNhd_harrisCayleyPoint_apply hdiff hmem hsm hp hpw l
    (harrisCayleyCoord n I d (E ((0 : ℝ) • Y))) (by rw [h0]; exact zero_mem_harrisCayleyDomain)
  have hc := AnalyticAt.comp (g := fun x => l (π (harrisCayleyPoint n I d x) w))
    (f := fun t : ℝ => harrisCayleyCoord n I d (E (t • Y))) hF hA
  refine hc.congr ?_
  filter_upwards [hev] with t ht
  simp only [Function.comp_apply, ht.2]

end Langlands.Shimura
