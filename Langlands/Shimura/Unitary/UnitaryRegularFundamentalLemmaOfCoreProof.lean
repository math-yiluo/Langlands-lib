import Langlands.Shimura.Unitary.UnitaryChartSatakeSum
import Langlands.BaseChange.Unitary.SimilitudeQuadraticWeights

/-! # The regular fundamental lemma in a CM chart -/
noncomputable section

set_option maxRecDepth 8000
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

open NumberField Topology
open Langlands.BaseChange.Unitary Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.UnitaryFundamentalLemma
open RelativeProduct
open CentralSimpleUnitaryData (unitaryLevel)

private theorem weight_out {P G : Type*} [Group P] [TopologicalSpace P] [Group G] [TopologicalSpace G]
    {J K : Subgroup P} {L : Subgroup G} (j : G ≃ₜ* J) (hL : ∀ x, x ∈ L ↔ (j x).val ∈ K)
    (W : P → ℂ) (hW : ∀ g k, k ∈ K → W (g * k) = W g)
    (q : G ⧸ L) (t u : G) (hq : q = QuotientGroup.mk (t * u)) :
    W (j q.out).val = W ((j t).val * (j u).val) := by
  have h := (hL _).mp (show (t * u)⁻¹ * q.out ∈ L from
    QuotientGroup.eq.mp (hq.symm.trans (QuotientGroup.out_eq' q).symm))
  rw [map_mul, map_inv, map_mul] at h
  have he := hW ((j t).val * (j u).val) _ h
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left] using he

attribute [local instance] cmCharZero cmValRel cmLocal

section CM
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {p n : ℕ} [Fact p.Prime] [NeZero n] {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  (hp : IsUnramifiedAt (rationalPrimePlace p) K)

local notation "V" => FinitePlacesAbove E (rationalPrimePlace p)
local notation "R" => cmRelative c hp
local notation "Q" => fun v : V => cmCoordinates v c hp

omit [NeZero n] in
private theorem cm_powers (t : LinearPoints K n p) (a : Exponents K n p) (ht : IsDiagonalPower a t)
    (v : V) : cmMatrix c hp t v = ((Q) v).powers p (fun w => a (cmLabel ⟨v,w⟩)) := by
  apply Units.ext
  funext w
  rw [QuadraticUnitaryCoordinates.powers_val]
  exact ht (cmLabel ⟨v,w⟩)

omit [NeZero n] in
private theorem cm_upper (u : LinearPoints K n p) (hu : IsUpperUnipotent u) (v : V)
    (w : (cmFibre v c hp).W) : MulEquiv.piUnits (cmMatrix c hp u v) w ∈
      GeneralLinear.upperUnipotent n ((cmFibre v c hp).B w) := by
  rw [GeneralLinear.mem_upperUnipotent_iff]
  exact ⟨hu.2 (cmLabel ⟨v,w⟩), hu.1 (cmLabel ⟨v,w⟩)⟩

/-- The prescribed norm pushforward gives the ambient tensor identity for any pair of lifts. -/
theorem cm_tensorIdentity (B : UnitarySphericalBaseChange c)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p))
    (a : ChartLift (cmOrdinary c hp) (K₀ (R)) (B.hom φ))
    (b : ChartLift (cmLinear c hp) (Kₑ (R)) φ) : TensorIdentity (R) a.ambient b.ambient := by
  classical
  refine tensorIdentity_of_weightedSum (R) a b (cmOrdinary_level c hp) (cmLinear_level c hp) ?_
  intro χ
  let W (e : Exponents K n p) := ∏ v : V, ((Q) v).powerWeight p (χ v) (fun w => e (cmLabel ⟨v,w⟩))
  refine Eq.trans ?_ ((B.sum_weight φ W).trans ?_)
  · apply Finset.sum_congr rfl
    intro q _
    apply congrArg (_ * ·)
    obtain ⟨t,u,ht,hu,hq⟩ := (B.unitaryIwasawa.exponent_spec q _).mp rfl
    refine (weight_out _ (cmOrdinary_level c hp) _ (productWeight_right _ χ) q t u hq).trans ?_
    apply Finset.prod_congr rfl
    intro v _
    exact ((Q) v).base_weight p (χ v) _ ((cmOrdinary c hp t).val v) ((cmOrdinary c hp u).val v)
      (cm_powers c hp _ _ ht v) (cm_upper c hp _ hu v)
  · symm
    apply Finset.sum_congr rfl
    intro q _
    apply congrArg (_ * ·)
    obtain ⟨t,u,ht,hu,hq⟩ := (B.linearIwasawa.exponent_spec q _).mp rfl
    let χ' := fun v => ((R) v).normCharacter (χ v)
    refine (weight_out _ (cmLinear_level c hp) _ (productWeight_right _ χ') q t u hq).trans ?_
    apply Finset.prod_congr rfl
    intro v _
    apply ((Q) v).upper_weight p (χ v) (fun w => B.linearIwasawa.exponent q (cmLabel ⟨v,w⟩))
      (cmUpperPoint c hp t v) (cmUpperPoint c hp u v)
    · exact (cmLinear_matrix c hp t v).trans (cm_powers c hp _ _ ht v)
    · rw [cmLinear_matrix]
      exact cm_upper c hp _ hu v

end CM

/-- Descent from relative similitudes to the regular unitary chart. -/
theorem unitaryRegularFundamentalLemmaOfCore : UnitaryRegularFundamentalLemmaOfCore := by
  intro core _
  refine ⟨?_, unitaryRegularUnitFundamentalLemma⟩
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D p _ c hp B φ
  have : NeZero n := ⟨(Nat.zero_lt_of_lt D.rank_gt_one).ne'⟩
  obtain ⟨a⟩ := nonempty_ordinaryLift c hp (B.hom φ)
  obtain ⟨b⟩ := nonempty_linearLift c hp φ
  exact unitaryRegularStableMatching_of_tensorIdentity c hp (fun v => core _ n (cmRelative c hp v))
    a b (cm_tensorIdentity c hp B φ a b)

end Langlands.Shimura.UnitaryFundamentalLemma
