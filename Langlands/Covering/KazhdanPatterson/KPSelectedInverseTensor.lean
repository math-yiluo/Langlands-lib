import Langlands.Covering.KazhdanPatterson.KPAdjacentSelectedProduct
import Langlands.Covering.KazhdanPatterson.KPSelectedInverseScales
import Langlands.Covering.KazhdanPatterson.KPSelectedFlatTensorTransfer

/-! # Composing normalized selected local tensors -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Set
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.CompletionPadic Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.AdelicCoordinateExhaustion Langlands.LocalFactor.PadicAbelian
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u v w

variable {K : Type u} [Field K] [NumberField K]

/-- The factor left by two opposite normalized local operators in the selected
coordinates, with integer mass one at the finite places. -/
def kpSelectedLocalInverseScale (n : ℕ) (χ : HeckeCharacter K) : KTheory.NumberFieldPlace K → ℂ
  | .inl v => (‖(n : FiniteCompletion K v)‖ : ℂ) /
      ((topologicalData v).residueCardinality : ℂ) ^
        (topologicalData v).multiplicativeConductor (χ.finiteComponent v)
  | .inr v => (n : ℂ) ^ v.mult

variable {n r : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1) (S : Finset (FinitePlace K))

private local instance (q : FinitePlace K) : MeasurableSpace (FiniteCompletion K q) := borel _

variable (μ : ∀ q : S, Measure (FiniteCompletion K q.val)) (i j : Fin r)

local notation "V" => (Fin r → ℂ)
local notation "L" => D.RestrictedLocalCovers
local notation "P" => kpSelectedCoverPlaces S
local notation "E" q:arg => (D.localCocycle q).Extension
local notation "w₀" => Equiv.swap i j
local notation "gap" => (fun ν : V => (n : ℂ) * (ν i - ν j))
local notation "H" => kpLocalHeightCharacter D
local notation "haar" q:arg => kpSelectedProductHaar S μ (kpSelectedCoverIndex S q)
local notation "J" b:arg q:arg φ:arg =>
  (fun η x => kpAdjacentSelectedLocalKernel D hA S η w₀ b x q φ)

/-- A forward continuation and inverse continuations at the reflected parameters
in an open dense set supplied separately. The reverse input is untwisted by its
local height before being varied in a new parameter. -/
def IsKPSelectedLocalInverse (a : L) (β : ℝ) (q : P) (Q Q' : ℂ → ℂ) (scale : ℂ)
    (U : Set V) (φ : E q.val → ℂ) : Prop :=
  ∃ F : V → E q.val → ℂ, IsKPSelectedLocalContinuation (haar q) gap β Q F
      (fun x : L => x q.val) (J a q φ) ∧
    ∀ ν ∈ U, -1 < β + (gap ν).re → β + (gap ν).re < 1 →
      let ν' := kpWeylParameter w₀ ν
      let φ' := fun y => (H ν' q.val y)⁻¹ * F ν y
      ∃ G : V → E q.val → ℂ, IsKPSelectedLocalContinuation (haar q) gap (-β) Q' G
        (fun x : L => x q.val) (J (a⁻¹) q φ') ∧
        ∀ y, G ν' y = scale * (H ν q.val y * φ y)

local notation "scalar" e:arg => ((kpSelectedPlaceCovolume K : ℂ)⁻¹ * e)

/-- Local inverse identities on the factors of a tensor expansion give a common
open dense set of parameters and a reverse expansion. The paired global scalar
condition cancels the local inverse scales there. -/
def KPSelectedInverseTensorStatement : Prop :=
  (∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) →
  ∀ (χ : HeckeCharacter K) (a : L) (β : ℝ) (Q Q' : P → ℂ → ℂ)
    {ι : Type w} (e : ι → ∀ q : P, E q.val → ℂ),
    (∀ q : P, ∃ U : Set V, IsOpen U ∧ Dense U ∧
      ∀ t, IsKPSelectedLocalInverse D hA S μ i j a β q (Q q) (Q' q)
        (kpSelectedLocalInverseScale n χ q.val) U (e t q)) →
    ∃ (U : Set V) (F : ι → ∀ q : P, V → E q.val → ℂ), IsOpen U ∧ Dense U ∧
      (∀ t (q : P), IsKPSelectedLocalContinuation (haar q) gap β (Q q) (F t q)
        (fun x : L => x q.val) (J a q (e t q))) ∧
      ∀ ν ∈ U, -1 < β + (gap ν).re → β + (gap ν).re < 1 →
        let ν' := kpWeylParameter w₀ ν
        let e' := fun t (q : P) y => (H ν' q.val y)⁻¹ * F t q ν y
        ∃ G : ι → ∀ q : P, V → E q.val → ℂ,
          (∀ t (q : P), IsKPSelectedLocalContinuation (haar q) gap (-β) (Q' q) (G t q)
            (fun x : L => x q.val) (J (a⁻¹) q (e' t q))) ∧
          ∀ (b b' : ℂ), b * b' = (kpSelectedPlaceCovolume K : ℂ) ^ 2 * kpSelectedConductorNorm χ S →
          ∀ (s : Finset ι) (k : ι → ℂ) (x : L),
            scalar b' * (∑ t ∈ s, (scalar b * k t) * ∏ q : P, G t q ν' (x q.val)) =
              (∏ q : P, H ν q.val (x q.val)) * ∑ t ∈ s, k t * ∏ q : P, e t q (x q.val)

set_option maxHeartbeats 650000 in
theorem kpSelectedInverseTensor : KPSelectedInverseTensorStatement.{u,v,w} D hA S μ i j := by
  intro hS χ a β Q Q' ι e hpair
  choose U ho hd hlocal using hpair
  have hforward (t : ι) (q : P) := hlocal q t
  unfold IsKPSelectedLocalInverse at hforward
  choose F hF hback using hforward
  refine ⟨⋂ q, U q, F, isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho hd, hF, ?_⟩
  intro ν hν hlow hhigh ν' e'
  have hrev (t : ι) (q : P) := hback t q ν (mem_iInter.mp hν q) hlow hhigh
  choose G hG hval using hrev
  refine ⟨G, hG, ?_⟩
  intro b b' hbb s k x
  have hscale : (scalar b * scalar b') * (∏ q : P, kpSelectedLocalInverseScale n χ q.val) = 1 := by
    have hp : (∏ q : P, kpSelectedLocalInverseScale n χ q.val) =
        ∏ q ∈ kpSelectedCoverPlaces S, kpSelectedLocalInverseScale n χ q := Finset.prod_attach _ _
    rw [hp, kpSelectedCoverPlaces, Finset.prod_disjSum, mul_comm (∏ v ∈ S, _)]
    exact kpSelectedInverseScales n χ S hS b b' hbb
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hprod : (∏ q : P, G t q ν' (x q.val)) =
      (∏ q : P, kpSelectedLocalInverseScale n χ q.val) *
        ((∏ q : P, H ν q.val (x q.val)) * ∏ q : P, e t q (x q.val)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => hval t q _
  rw [hprod]
  conv_rhs => rw [← one_mul ((∏ q : P, H ν q.val (x q.val)) * _), ← hscale]
  ring

end Langlands.KazhdanPatterson
