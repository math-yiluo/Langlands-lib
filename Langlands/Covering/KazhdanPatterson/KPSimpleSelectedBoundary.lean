import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedEulerIntegral

/-! # Reindexing the selected rectangle boundary sum -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Function Set KTheory KummerTheory NumberField IsDedekindDomain Langlands.Global
open GlobalClassFieldTheory.ClassFieldAxiom
open Langlands.GaloisCohomology (UnitsModPow unitsPow)
open WeilHilbertSymbol (kpSimpleCorootWeight)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K A : Type u} [Field K] [NumberField K] [CommGroup A] (n : ℕ+) {r : ℕ}
  (D : RestrictedProductCocycleData
    (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) (n : ℕ)) r) A)
  {i j : Fin r} (hne : i ≠ j) (S : Finset (Langlands.Global.FinitePlace K))

local notation "E" => D.cocycle.Extension
local notation "I" => KPSelectedProductIndex S
local notation "e" => _root_.IdeleGroup.equivAdeleRingUnits (K := K)
local notation "W" => kpSimpleCorootWeight (K := K) (n := (n : ℕ))
local notation "H" => supportedIdelePowerLocalUnitSubgroup (K := K) n S ∅

/-- The selected rectangle boundary values, weighted by their masses. -/
def kpSimpleSelectedBoundarySum (f : E → ℂ) (g : E) : ℂ :=
  ∑' q : KPSelectedCutChoice S (n : ℕ),
    ((∏ k : I, (q k).elim 0 (fun _ => kpSelectedPowerClassMass S (n : ℕ) k) : ℝ) : ℂ) *
      kpSimpleSelectedCutCoefficient D hne S (kpSelectedCutRepresentatives S q) 0 f g 0

/-- The nonzero-mass rectangles use only tails. Their boundary sum is the
common mass times the sum over the supported idèle power classes. -/
def KPSimpleSelectedBoundaryStatement : Prop :=
  (primitiveRoots (n : ℕ) K).Nonempty →
  (∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) (n : ℕ)) →
  ∀ (f : E → ℂ) (g : E) (coef : SupportedRootClasses K n S → ℂ),
  (∀ b : supportedRootIdeles K S, coef (QuotientGroup.mk' H b) =
    ((W 0 (e (b : _root_.IdeleGroup K)))⁻¹ : ℂˣ) *
      f (kpAdelicCorootLift D hne (e (b : _root_.IdeleGroup K)) * g)) →
  kpSimpleSelectedBoundarySum n D hne S f g =
    (((n : ℕ) : ℂ) ^ totalPlaceCard (K := K) S)⁻¹ * ∑ᶠ q, coef q

set_option maxHeartbeats 650000 in
theorem kpSimpleSelectedBoundary : KPSimpleSelectedBoundaryStatement n D hne S := by
  intro hζ hS f g coef hcoef
  let C := KPSelectedCutChoice S (n : ℕ)
  let B := KPSelectedPlacePowerClasses S (n : ℕ)
  let tail (q : B) : C := Sum.rec (fun w => some (q.1 w)) (fun v => some (q.2 v))
  let reps (q : B) : KPSelectedPlaceUnits S := (fun w => (q.1 w).out, fun v => (q.2 v).out)
  let m := (((n : ℕ) : ℂ) ^ totalPlaceCard (K := K) S)⁻¹
  let F (q : C) :=
    ((∏ k : I, (q k).elim 0 (fun _ => kpSelectedPowerClassMass S (n : ℕ) k) : ℝ) : ℂ) *
      kpSimpleSelectedCutCoefficient D hne S (kpSelectedCutRepresentatives S q) 0 f g 0
  let : Finite C := finite_kpSelectedCutChoice S n hζ
  let : Fintype C := Fintype.ofFinite C
  have hinj : Injective tail := by
    intro q q' h
    apply Prod.ext
    · funext w
      exact Option.some.inj (congrFun h (.inl w))
    · funext v
      exact Option.some.inj (congrFun h (.inr v))
  have hsupp (q : C) (hq : q ∉ range tail) : F q = 0 := by
    have hnone : ∃ k, q k = none := by
      by_contra hn
      have h (k : I) : q k ≠ none := fun hk => hn ⟨k, hk⟩
      apply hq
      refine ⟨(fun w => (q (.inl w)).getD 1, fun v => (q (.inr v)).getD 1), ?_⟩
      have hsome (k : I) : some ((q k).getD 1) = q k := by
        cases hk : q k with
        | none => exact (h k hk).elim
        | some a => rfl
      funext k
      rcases k with w | v
      · exact hsome (.inl w)
      · exact hsome (.inr v)
    obtain ⟨k, hk⟩ := hnone
    have hz : (∏ k : I, (q k).elim 0 (fun _ => kpSelectedPowerClassMass S (n : ℕ) k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk]; rfl)
    simp only [F, hz, Complex.ofReal_zero, zero_mul]
  have hreps (q : B) : kpSelectedPlacePowerClass S n (reps q) = q := by
    apply Prod.ext
    · funext w
      exact Quotient.out_eq (q.1 w)
    · funext v
      exact Quotient.out_eq (q.2 v)
  have hInv (q : B) :
      kpSelectedPlaceIdele S (kpSelectedRectangleRepresentativeUnits S
        (kpSelectedCutRepresentatives S (tail q))) = (kpSelectedPlaceIdele S (reps q))⁻¹ := by
    let b := kpSelectedRectangleRepresentativeUnits S (kpSelectedCutRepresentatives S (tail q))
    apply Subtype.ext
    apply Prod.ext
    · apply ContinuousMulEquiv.piUnits.injective
      funext w
      change _root_.IdeleGroup.infiniteComponent w (kpSelectedPlaceIdele S b : _root_.IdeleGroup K) =
        _root_.IdeleGroup.infiniteComponent w ((kpSelectedPlaceIdele S (reps q) : _root_.IdeleGroup K)⁻¹)
      rw [map_inv, kpSelectedPlaceIdele_infinite, kpSelectedPlaceIdele_infinite]
      rfl
    · apply Subtype.ext
      funext v
      change _root_.IdeleGroup.finiteComponent v (kpSelectedPlaceIdele S b : _root_.IdeleGroup K) =
        _root_.IdeleGroup.finiteComponent v ((kpSelectedPlaceIdele S (reps q) : _root_.IdeleGroup K)⁻¹)
      rw [map_inv]
      by_cases hv : v ∈ S
      · rw [kpSelectedPlaceIdele_finite (v := ⟨v, hv⟩), kpSelectedPlaceIdele_finite (v := ⟨v, hv⟩)]
        rfl
      · rw [kpSelectedPlaceIdele_finite_of_notMem _ _ _ hv,
          kpSelectedPlaceIdele_finite_of_notMem _ _ _ hv, inv_one]
  have hMass : ((∏ k : I, kpSelectedPowerClassMass S (n : ℕ) k : ℝ) : ℂ) = m := by
    simp only [Fintype.prod_sum_type, kpSelectedPowerClassMass]
    rw [kpSimpleDivisorMassProduct n S hζ hS]
    push_cast [m]
    rfl
  have hTail (q : B) : F (tail q) = m * coef ((QuotientGroup.mk' H (kpSelectedPlaceIdele S (reps q)))⁻¹) := by
    have ha (k : I) : ((kpSelectedCutRepresentatives S (tail q)) k).isSome := by
      cases k <;> rfl
    have hm (k : I) : (tail q k).elim 0 (fun _ => kpSelectedPowerClassMass S (n : ℕ) k) =
        kpSelectedPowerClassMass S (n : ℕ) k := by
      cases k <;> rfl
    dsimp only [F]
    simp_rw [hm]
    rw [hMass, kpSimpleSelectedCutCoefficient_zero D hne S _ ha, hInv q,
      ← hcoef, map_inv]
  change ∑' q : C, F q = m * ∑ᶠ q, coef q
  rw [tsum_fintype, ← finsum_eq_sum_of_fintype]
  calc
    (∑ᶠ q, F q) = ∑ᶠ q ∈ range tail, F q := by
      rw [finsum_mem_def]
      refine finsum_congr fun q => ?_
      by_cases hq : q ∈ range tail
      · rw [indicator_of_mem hq]
      · rw [indicator_of_notMem hq, hsupp q hq]
    _ = ∑ᶠ q : B, F (tail q) := finsum_mem_range hinj
    _ = m * ∑ᶠ q : B, coef ((QuotientGroup.mk' H (kpSelectedPlaceIdele S (reps q)))⁻¹) := by
      simp_rw [hTail]
      exact (smul_finsum m _).symm
    _ = m * ∑ᶠ q, coef q := congrArg (m * ·) (kpSelectedPlaceClassSum S n reps hreps coef)

end Langlands.KazhdanPatterson
