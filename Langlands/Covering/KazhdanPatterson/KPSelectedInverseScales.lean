import Langlands.Covering.KazhdanPatterson.KPHeckeEpsilonConductorShift
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover

/-! # Cancellation of the selected-place rank-one inverse scales -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField hiding FinitePlace InfinitePlace
open Langlands.Global Langlands.Global.CompletionPadic
open Langlands.LocalFactor.PadicAbelian
open scoped BigOperators Classical NNReal

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- In the idelic product formula for the degree, the unselected finite places
contribute one if they are tame. -/
theorem kpSelectedDegree_norm_product (n : ℕ) [NeZero n] (S : Finset (FinitePlace K))
    (hS : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) :
    (∏ v : InfinitePlace K, (n : ℝ) ^ v.mult) *
      (∏ v ∈ S, ‖(n : FiniteCompletion K v)‖) = 1 := by
  let a : Kˣ := Units.mk0 (n : K) (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have ha := congrArg (fun x : ℝ≥0ˣ => ((x : ℝ≥0) : ℝ))
    (IdeleAbsoluteValue.full_diagonalUnits K a)
  rw [IdeleAbsoluteValue.coe_full] at ha
  change (∏ v : InfinitePlace K, ‖algebraMap K (InfiniteCompletion K v) (n : K)‖ ^ v.mult) *
    (∏ᶠ v : FinitePlace K, ‖algebraMap K (FiniteCompletion K v) (n : K)‖) = 1 at ha
  have harch (v : InfinitePlace K) :
      ‖algebraMap K (InfiniteCompletion K v) (n : K)‖ = (n : ℝ) := by
    change ‖((WithAbs.equiv v.1).symm (n : K) : v.Completion)‖ = _
    rw [NumberField.InfinitePlace.Completion.norm_coe,
      (WithAbs.equiv v.1).apply_symm_apply, ← v.norm_embedding_eq,
      map_natCast, Complex.norm_natCast]
  have hfinite (v : FinitePlace K) :
      ‖algebraMap K (FiniteCompletion K v) (n : K)‖ = ‖(n : FiniteCompletion K v)‖ := by
    rw [map_natCast]
  have hsupp : Function.mulSupport (fun v : FinitePlace K => ‖(n : FiniteCompletion K v)‖) ⊆ S := by
    intro v hv
    by_contra hn
    apply hv
    change ‖(n : FiniteCompletion K v)‖ = 1
    rw [← hfinite v]
    exact (NumberField.FinitePlace.norm_embedding v (n : K)).trans (hS v hn)
  simp_rw [harch, hfinite] at ha
  rwa [finprod_eq_prod_of_mulSupport_subset _ hsupp] at ha

/-- The two global epsilon multipliers divided by the covolume and the product
of the local inverse scales multiply to one. The local norms of the degree use
the archimedean multiplicities, and the finite scales have integer mass one. -/
def KPSelectedInverseScalesStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (χ : HeckeCharacter K) (S : Finset (FinitePlace K)),
    (∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) →
    ∀ (e e' : ℂ),
    e * e' = (kpSelectedPlaceCovolume K : ℂ) ^ 2 * kpSelectedConductorNorm χ S →
    (((kpSelectedPlaceCovolume K : ℂ)⁻¹ * e) *
      ((kpSelectedPlaceCovolume K : ℂ)⁻¹ * e')) *
      ((∏ v : InfinitePlace K, (n : ℂ) ^ v.mult) *
        ∏ v ∈ S, (‖(n : FiniteCompletion K v)‖ : ℂ) /
          ((topologicalData v).residueCardinality : ℂ) ^
            (topologicalData v).multiplicativeConductor (χ.finiteComponent v)) = 1

theorem kpSelectedInverseScales : KPSelectedInverseScalesStatement (K := K) := by
  intro n hn χ S hS e e' he
  have hdegree : (∏ v : InfinitePlace K, (n : ℂ) ^ v.mult) *
      (∏ v ∈ S, (‖(n : FiniteCompletion K v)‖ : ℂ)) = 1 := by
    exact_mod_cast kpSelectedDegree_norm_product n S hS
  have hcov : (kpSelectedPlaceCovolume K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr kpSelectedPlaceCovolume_pos.ne'
  have hcond : kpSelectedConductorNorm χ S ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    have hq : 0 < (topologicalData v).residueCardinality := by
      exact_mod_cast residueCardinality_pos' (topologicalData v)
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')
  rw [Finset.prod_div_distrib]
  let B : ℂ := kpSelectedPlaceCovolume K
  let Q := kpSelectedConductorNorm χ S
  let A := ∏ v : InfinitePlace K, (n : ℂ) ^ v.mult
  let P := ∏ v ∈ S, (‖(n : FiniteCompletion K v)‖ : ℂ)
  change (B⁻¹ * e * (B⁻¹ * e')) * (A * (P / Q)) = 1
  calc
    _ = (e * e') * (A * P) / (B ^ 2 * Q) := by
      simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
      ring
    _ = 1 := by
      rw [show e * e' = B ^ 2 * Q from he, show A * P = 1 from hdegree, mul_one,
        div_self (mul_ne_zero (pow_ne_zero _ hcov) hcond)]

end Langlands.KazhdanPatterson
