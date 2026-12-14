import Langlands.Shimura.Unitary.HarrisClozelChartDual
import Langlands.Shimura.Unitary.UnitaryChartCentralizerConj
import Langlands.Shimura.Unitary.FiniteModels

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4096

open NumberField Langlands.Global.AdelicFunctoriality
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open KottwitzUnramified UnitaryFundamentalLemma LevelHecke CentralSimpleUnitaryData
open KottwitzLocal FiniteUnitary

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

local notation "P" => rationalPrimePlace p
local notation "M" => MatrixProduct K P n
local notation "L" => LinearPoints K n p
local notation "U" => UnitaryPoints p D
local notation "J" => unitaryLevel c

theorem chartUnit_range (x : L) : x ∈ Set.range (chartUnit c) ↔ chartTwist c x = x := by
  have he : chartTwist c x = x ↔ linearUnit c x ∈ (D.rationalInvolution.baseChange (BaseField p)).unitary := by
    rw [← (chartLinearEquiv c).injective.eq_iff, chartLinearEquiv_apply, chartLinearEquiv_apply,
      linearUnit_chartTwist, eq_comm]
    rfl
  rw [he]
  constructor
  · rintro ⟨y, rfl⟩
    rw [linearUnit_chartUnit]
    exact (D.unitaryLocalPointsEquiv P y).2
  · intro hx
    let e := D.unitaryLocalPointsEquiv P
    refine ⟨e.symm ⟨linearUnit c x, hx⟩, (chartLinearEquiv c).injective ?_⟩
    rw [chartLinearEquiv_apply, linearUnit_chartUnit]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨linearUnit c x, hx⟩)

theorem linearDual_chartTwist (x : L) : linearDual (chartTwist c x) = chartTwist c (linearDual x) := by
  apply Units.ext
  change antiTranspose ((↑((chartTwist c x)⁻¹) : M)) = _
  rw [← map_inv]
  let θ := transportedInvolution D.toSecondKindInvolution c.charts
  change antiTranspose (θ (↑((x⁻¹)⁻¹) : M)) = θ (antiTranspose x.val)
  rw [inv_inv]
  funext w
  apply Matrix.ext
  intro i j
  change θ x.val w j.rev i.rev = θ (antiTranspose x.val) w i j
  unfold θ
  rw [c.involution_eq, c.involution_eq]
  rfl

theorem linearDual_mem_range (x : U) : linearDual (chartUnit c x) ∈ Set.range (chartUnit c) := by
  rw [chartUnit_range, ← linearDual_chartTwist, (chartUnit_range c _).mp ⟨x, rfl⟩]

/-- The restriction of inverse antidiagonal transpose to the unitary group. -/
def unitaryDual : U →* U where
  toFun x := (linearDual_mem_range c x).choose
  map_one' := by
    apply chartUnit_injective c
    rw [(linearDual_mem_range c 1).choose_spec, map_one, map_one]
  map_mul' x y := by
    apply chartUnit_injective c
    rw [(linearDual_mem_range c (x * y)).choose_spec, map_mul, map_mul, map_mul,
      (linearDual_mem_range c x).choose_spec, (linearDual_mem_range c y).choose_spec]

theorem chartUnit_unitaryDual (x : U) : chartUnit c (unitaryDual c x) = linearDual (chartUnit c x) :=
  (linearDual_mem_range c x).choose_spec

theorem unitaryDual_involutive : Function.Involutive (unitaryDual c) := by
  intro x
  apply chartUnit_injective c
  rw [chartUnit_unitaryDual, chartUnit_unitaryDual, linearDual_involutive _]

theorem unitaryDual_mem (x : U) (hx : x ∈ J) : unitaryDual c x ∈ J := by
  change chartUnit c (unitaryDual c x) ∈ linearLevel K n p
  rw [chartUnit_unitaryDual]
  exact linearDual_mem _ hx

theorem unitaryDual_exponent (I : UnitaryIwasawaExponents c) (q : U ⧸ J) :
    I.exponent (dualCosets (unitaryDual c) (unitaryDual_involutive c) (unitaryDual_mem c) q) =
      dualExponent (I.exponent q) := by
  apply (I.exponent_spec _ _).mpr
  obtain ⟨t, u, ht, hu, hq⟩ := (I.exponent_spec q _).mp rfl
  refine ⟨unitaryDual c t, unitaryDual c u, ?_, ?_, ?_⟩
  · rw [chartUnit_unitaryDual]
    exact linearDual_diagonal ht
  · rw [chartUnit_unitaryDual]
    exact linearDual_upper hu
  · rw [hq, dualCosets_mk, map_mul]

open SatakeAlgebra

/-- The antidiagonal permutation in the product of general linear groups. -/
def reversalMatrix : L where
  val := fun w => maxWittGram (w.1.adicCompletion K) n
  inv := fun w => maxWittGram (w.1.adicCompletion K) n
  val_inv := funext fun _ => maxWittGram_sq _
  inv_val := funext fun _ => maxWittGram_sq _

local notation "R" => reversalMatrix (K := K) (n := n) (p := p)

omit [IsTotallyComplex K] in
theorem reversalMatrix_mem : R ∈ linearLevel K n p := by
  have h : (R).val ∈ integralMatrices K P n := by
    intro w i j
    change (if i.rev = j then 1 else 0 : w.1.adicCompletion K) ∈ w.1.adicCompletionIntegers K
    split <;> simp
  exact ⟨h, h⟩

theorem chartTwist_reversalMatrix : chartTwist c R = R := by
  apply Units.ext
  change transportedInvolution D.toSecondKindInvolution c.charts (R).val = (R).val
  funext w i j
  rw [c.involution_eq]
  simp only [reversalMatrix, maxWittGram, Fin.rev_rev, apply_ite (c.conj w), map_one, map_zero,
    eq_comm (a := j)]

omit [IsTotallyComplex K] in
theorem reversalMatrix_mul (X : M) (w : FinitePlacesAbove K P) (i j : Fin n) :
    ((R).val * X * (R).val) w i j = X w i.rev j.rev := by
  have h (k : Fin n) : ((R).val * X) w i k = X w i.rev k := by
    simp only [reversalMatrix, Pi.mul_apply, Matrix.mul_apply, maxWittGram, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Pi.mul_apply, Matrix.mul_apply]
  simp only [reversalMatrix, maxWittGram, Fin.rev_eq_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact h _

variable [IsScalarTower E K A]

theorem unitaryDual_torus (x : unitaryTorus c) :
    ∃ k ∈ J, unitaryDual c x.1 = k * x.1⁻¹ * k := by
  obtain ⟨k, hk⟩ := (chartUnit_range c R).mpr (chartTwist_reversalMatrix c)
  refine ⟨k, ?_, ?_⟩
  · change chartUnit c k ∈ linearLevel K n p
    rw [hk]
    exact reversalMatrix_mem
  · have hd : ∀ w, ((chartUnit c x.1⁻¹).val w).IsDiag := by
      change ∀ w, Matrix.IsDiag ((pointUnit c.charts (D.unitaryLocalInclusion P (x.1⁻¹)) : M) w)
      apply (c.mem_torus_iff (D.unitaryLocalInclusion P (x.1⁻¹))).mp
      exact (unitaryTorus c).inv_mem x.2
    apply chartUnit_injective c
    rw [chartUnit_unitaryDual, map_mul, map_mul, hk]
    apply Units.ext
    change antiTranspose (chartUnit c x.1).inv = (R).val * (chartUnit c x.1⁻¹).val * (R).val
    funext w i j
    rw [antiTranspose_apply, reversalMatrix_mul]
    change ((chartUnit c x.1)⁻¹ : L).val w j.rev i.rev = _
    rw [← map_inv]
    exact congrArg (fun m => m i.rev j.rev) (hd w).isSymm

theorem level_biInvariant {G : Type} [Group G] {H : Subgroup G} (a : LevelHeckeAlgebra ℚ H)
    {k l : G} (hk : k ∈ H) (hl : l ∈ H) (g : G) :
    a.1 ((k * g * l : G) : G ⧸ H) = a.1 (g : G ⧸ H) := by
  rw [QuotientGroup.mk_mul_of_mem _ hl]
  exact heckeFun_smul a hk (g : G ⧸ H)

theorem unitaryDual_hecke (hp : IsUnramifiedAt P K) (a : LevelHeckeAlgebra ℚ J) (x : U) :
    a.1 (unitaryDual c x : U ⧸ J) = a.1 ((x⁻¹ : U) : U ⧸ J) := by
  obtain ⟨m, _, k, hk, l, hl, hx⟩ := exists_unitary_cartan c hp x
  obtain ⟨j, hj, hj'⟩ := unitaryDual_torus c (unitaryCocharPoint c m.1 m.2)
  rw [hx, map_mul, map_mul, level_biInvariant a (unitaryDual_mem c k hk) (unitaryDual_mem c l hl),
    hj', level_biInvariant a hj hj, mul_inv_rev, mul_inv_rev, ← mul_assoc,
    level_biInvariant a (inv_mem hl) (inv_mem hk)]

end Langlands.Shimura.HarrisClozel
