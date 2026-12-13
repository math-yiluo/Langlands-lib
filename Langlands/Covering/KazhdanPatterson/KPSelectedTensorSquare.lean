import Langlands.Covering.KazhdanPatterson.KPSelectedInverseTensor

/-! # Recovering flat values from two selected tensor formulas -/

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

universe u v

variable {K : Type u} [Field K] [NumberField K]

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
local notation "scalar" e:arg => ((kpSelectedPlaceCovolume K : ℂ)⁻¹ * e)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "G" => D.cocycle.Extension
local notation "Tuple" => (∀ q : P, E q.val)
local notation "Tail" => (∀ q, E q → ℂ)
local notation "swap" => kpWeylParameter w₀
local notation "level" x:arg => (∀ q ∉ P, x q ∈ D.liftedLevel q)

/-- A flat value computed by the selected tensor formula whenever the input has
an expansion with the specified tails and the factors admit local continuations. -/
def IsKPSelectedTensorValue (a : L) (β : ℝ) (Q : P → ℂ → ℂ) (ν : V) (b : ℂ)
    (f : G → ℂ) (Φ : Tail) (f' : G → ℂ) : Prop :=
  ∀ (s : Finset Tuple) (k : Tuple → ℂ) (e : Tuple → ∀ q : P, E q.val → ℂ),
    (∀ y : L, f (D.coverMap y) = (∑ t ∈ s, k t * ∏ q : P, e t q (y q.val)) *
      ∏ᶠ q : {q // q ∉ P}, Φ q.val (y q.val)) →
    ∀ F : Tuple → ∀ q : P, V → E q.val → ℂ,
      (∀ t ∈ s, ∀ q : P, IsKPSelectedLocalContinuation (haar q) gap β (Q q) (F t q)
        (fun x : L => x q.val) (J a q (e t q))) →
    ∀ x : L, level x → flatBorelFamily p f' (swap ν) (D.coverMap x) =
      scalar b * ∑ t ∈ s, k t * ∏ q : P, F t q ν (x q.val)

/-- Two selected formulas with opposite lifts and paired scalars recover the
original untwisted values at representatives in the lifted levels off the selection. -/
def KPSelectedTensorSquareStatement : Prop :=
  (∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) →
  ∀ (χ : HeckeCharacter K) (a : L) (β : ℝ) (Q Q' : P → ℂ → ℂ)
    (f : G → ℂ) (φ : Tuple → ℂ) (Φ : Tail),
    (∀ q ∉ P, ∀ y ∈ D.liftedLevel q, Φ q y = 1) →
    (∀ x : L, f (D.coverMap x) =
      φ (fun q => x q.val) * ∏ᶠ q : {q // q ∉ P}, Φ q.val (x q.val)) →
    (∃ (s : Finset Tuple) (e : Tuple → ∀ q : P, E q.val → ℂ),
      (∀ y, φ y = ∑ t ∈ s, φ t * ∏ q : P, e t q (y q)) ∧
      ∀ q : P, ∃ U : Set V, IsOpen U ∧ Dense U ∧
        ∀ t, IsKPSelectedLocalInverse D hA S μ i j a β q (Q q) (Q' q)
          (kpSelectedLocalInverseScale n χ q.val) U (e t q)) →
    ∃ U : Set V, IsOpen U ∧ Dense U ∧
      ∀ ν ∈ U, -1 < β + (gap ν).re → β + (gap ν).re < 1 →
      ∀ (b b' : ℂ), b * b' = (kpSelectedPlaceCovolume K : ℂ) ^ 2 * kpSelectedConductorNorm χ S →
      ∀ (f' f'' : G → ℂ) (φ' : Tuple → ℂ) (Φ' : Tail),
        (∀ q ∉ P, Φ' q 1 = 1) →
        (∀ x : L, f' (D.coverMap x) =
          φ' (fun q => x q.val) * ∏ᶠ q : {q // q ∉ P}, Φ' q.val (x q.val)) →
        IsKPSelectedTensorValue D hA S μ i j a β Q ν b f Φ f' →
        IsKPSelectedTensorValue D hA S μ i j a⁻¹ (-β) Q' (swap ν) b' f' Φ' f'' →
        ∀ x : L, level x → f'' (D.coverMap x) = f (D.coverMap x)


set_option maxHeartbeats 850000 in
theorem kpSelectedTensorSquare : KPSelectedTensorSquareStatement D hA S μ i j := by
  rintro hS χ a β Q Q' f φ Φ hΦ hfac ⟨s, e, he, hpair⟩
  obtain ⟨U, F, ho, hd, hF, hback⟩ := kpSelectedInverseTensor D hA S μ i j hS χ a β Q Q' e hpair
  refine ⟨U, ho, hd, ?_⟩
  intro ν hν hlo hhi b b' hbb f' f'' φ' Φ' hΦ' hfac' hfirst hsecond x hx
  let ν' := swap ν
  let e' := fun t (q : P) y => (H ν' q.val y)⁻¹ * F t q ν y
  obtain ⟨R, hR, heval⟩ := hback ν hν hlo hhi
  have hforward := hfirst s φ e (fun y => by rw [hfac, he]) F (fun t _ => hF t)
  have hreverse := kpSelectedFlatTensorTransfer D P ν' f' φ' Φ' hΦ' hfac' s φ
    (fun t q => F t q ν) (scalar b) (fun y hy => hforward y (fun q hq => by
      rw [hy q hq]; exact one_mem _))
  have hfinal := (hsecond s (fun t => scalar b * φ t) e' hreverse R (fun t _ => hR t) x hx).trans
    (heval b b' hbb s φ x)
  have hswap : swap ν' = ν := by
    funext k
    simp [ν', kpWeylParameter]
  have hsupp : Function.mulSupport (fun q => kpLocalEmbeddedIwasawaHeight D q ν (x q)) ⊆
      (P : Set (KTheory.NumberFieldPlace K)) := by
    intro q hq
    by_contra hn
    exact hq (kpLocalEmbeddedIwasawaHeight_eq_one_of_mem_liftedLevel D q ν (hx q hn))
  have hheight : borelIwasawaHeightCharacter ν (p (D.coverMap x)) =
      ∏ q : P, H ν q.val (x q.val) := by
    rw [borelIwasawaHeightCharacter_coverMap_eq_finprod, finprod_eq_prod_of_mulSupport_subset _ hsupp]
    exact (Finset.prod_attach P (fun q => kpLocalEmbeddedIwasawaHeight D q ν (x q))).symm
  have hn : (∏ q : P, H ν q.val (x q.val)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _
  change flatBorelFamily p f'' (swap ν') _ = _ at hfinal
  rw [hswap, flatBorelFamily_eq_borelIwasawaHeightCharacter, hheight] at hfinal
  have htail (q : {q // q ∉ P}) : Φ q.val (x q.val) = 1 :=
    hΦ q.val q.property _ (hx q.val q.property)
  rw [hfac, he]
  simp_rw [htail, finprod_one, mul_one]
  exact mul_left_cancel₀ hn hfinal

end Langlands.KazhdanPatterson
