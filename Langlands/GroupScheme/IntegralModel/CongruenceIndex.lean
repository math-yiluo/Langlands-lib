import Langlands.GroupScheme.IntegralModel.CongruenceLieSurjectivityProof
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient

/-! # Congruence indices for smooth integral models -/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped CategoryTheory.MonObj Pointwise TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

universe u

namespace Langlands.GroupScheme.IntegralModel

section Coefficients

variable (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]

local notation "𝔪" => IsLocalRing.maximalIdeal R

/-- The coefficient ideal for two consecutive positive congruence levels is
linearly equivalent over the base ring to its residue field when the maximal
ideal is nonzero and principal. -/
def congruenceTransitionIdealSuccEquiv (hprincipal : (𝔪).IsPrincipal) (hne : 𝔪 ≠ ⊥)
    (n : ℕ+) :
    IsLocalRing.ResidueField R ≃ₗ[R]
      congruenceTransitionIdeal R (n := n) (m := (n : ℕ).succPNat)
        (Nat.le_succ (n : ℕ)) := by
  let J : Ideal R := 𝔪 ^ (n : ℕ)
  have heq : (𝔪 • ⊤ : Submodule R J) =
      Submodule.comap J.subtype (𝔪 ^ ((n : ℕ) + 1) : Ideal R) := by
    ext x
    rw [Submodule.mem_smul_top_iff, Submodule.mem_comap]
    change (x : R) ∈ (𝔪 * 𝔪 ^ (n : ℕ) : Ideal R) ↔
      (x : R) ∈ (𝔪 ^ ((n : ℕ) + 1) : Ideal R)
    rw [pow_succ']
  let e : (R ⧸ 𝔪) ≃ₗ[R] J ⧸ (𝔪 • ⊤ : Submodule R J) :=
    Ideal.quotEquivPowQuotPowSucc hprincipal hne (n : ℕ)
  let f := congruenceIdealQuotientEquiv R (n := n) (m := (n : ℕ).succPNat) (Nat.le_succ (n : ℕ))
  exact (e.trans (Submodule.quotEquivOfEq _ _ heq)).trans f

end Coefficients

section Model

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [HenselianLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)

/-- The first principal congruence subgroup has index the order of the special
fibre over the residue field. -/
theorem relIndex_congruenceSubgroupAt_one (hM : M.IsSmooth) :
    (M.congruenceSubgroupAt 1).relIndex M.integralPoints =
      Nat.card (rationalPoints M.specialFibre) := by
  rw [congruenceSubgroupAt, integralPoints, ← Subgroup.map_top,
    Subgroup.relIndex_map_map_of_injective _ _ M.integralPointMap_injective,
    Subgroup.relIndex_top_right, M.congruenceKernelAt_one]
  change M.reduction.ker.index = _
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (M.reduction_surjective hM)]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

variable [IsAffineHom G.X.hom]

local notation "𝔪" => IsLocalRing.maximalIdeal R

/-- The index of a successive positive level is the residue field size raised
 to the rank of the model's Lie module. -/
theorem relIndex_congruenceSubgroupAt_succ (hM : M.IsSmooth)
    (hprincipal : (𝔪).IsPrincipal) (hne : 𝔪 ≠ ⊥) {d : ℕ} (b : Basis (Fin d) R M.LieModule)
    (n : ℕ+) :
    (M.congruenceSubgroupAt (n : ℕ).succPNat).relIndex (M.congruenceSubgroupAt n) =
      Nat.card (IsLocalRing.ResidueField R) ^ d := by
  let m := (n : ℕ).succPNat
  have hnm : n ≤ m := Nat.le_succ (n : ℕ)
  have hm : (m : ℕ) ≤ 2 * (n : ℕ) := by
    have hn := n.pos
    change (n : ℕ) + 1 ≤ 2 * (n : ℕ)
    omega
  let f := M.congruenceLieQuotientHom hM hnm hm
  let e := M.congruenceLieTensorEquiv hM hnm
  let c := congruenceTransitionIdealSuccEquiv R hprincipal hne n
  calc
    _ = Nat.card (Multiplicative (M.congruenceLieQuotient n m)) :=
      Nat.card_congr (Equiv.ofBijective f (M.congruenceLieQuotientHom_bijective hM hnm hm))
    _ = Nat.card (IsLocalRing.ResidueField R ⊗[R] M.LieModule) :=
      Nat.card_congr (e.symm.trans (TensorProduct.congr c.symm (LinearEquiv.refl R _))).toEquiv
    _ = _ := by
      rw [Nat.card_congr (b.baseChange (IsLocalRing.ResidueField R)).equivFun.toEquiv,
        Nat.card_fun, Nat.card_fin]

/-- The index of level `n + 1` is the order of the special fibre times `n`
successive Lie quotient factors. -/
theorem relIndex_congruenceSubgroupAt_integralPoints (hM : M.IsSmooth)
    (hprincipal : (𝔪).IsPrincipal) (hne : 𝔪 ≠ ⊥) {d : ℕ} (b : Basis (Fin d) R M.LieModule)
    (n : ℕ) :
    (M.congruenceSubgroupAt n.succPNat).relIndex M.integralPoints =
      (Nat.card (IsLocalRing.ResidueField R) ^ d) ^ n * Nat.card (rationalPoints M.specialFibre) := by
  induction n with
  | zero =>
    change (M.congruenceSubgroupAt 1).relIndex M.integralPoints = _
    simpa only [pow_zero, one_mul] using M.relIndex_congruenceSubgroupAt_one hM
  | succ n ih =>
    have hle : n.succPNat ≤ n.succ.succPNat := Nat.le_succ (n + 1)
    have hstep := M.relIndex_congruenceSubgroupAt_succ hM hprincipal hne b n.succPNat
    rw [Nat.succPNat_coe] at hstep
    rw [← Subgroup.relIndex_mul_relIndex _ (M.congruenceSubgroupAt n.succPNat) _
      (M.congruenceSubgroupAt_antitone hle)
      (M.congruenceSubgroupAt_le_integralPoints n.succPNat),
      hstep, ih, pow_succ]
    ac_rfl

end Model

end Langlands.GroupScheme.IntegralModel
