import Langlands.Endoscopy.Weighted.LogGermTransferProof
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Orbit sums and pullback of logarithmic expansions -/

noncomputable section
open Filter Topology Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.LogGerm

universe u

variable {I J : Type} [Fintype I] [Fintype J]

/-- On split tori, the row indexed by `j` gives the pullback of coordinate `j`. -/
def torusMap {F : Type u} [Field F] (D : J → I → ℤ) : Torus F I →* Torus F J where
  toFun a j := eval (D j) a
  map_one' := by ext j; simp [eval]
  map_mul' a b := by ext j; simp [eval, mul_zpow, Finset.prod_mul_distrib]

/-- Pullback on integral characters. -/
def pullChar (D : J → I → ℤ) (α : J → ℤ) : I → ℤ := fun i => ∑ j, D j i * α j

/-- Pullback on real character spaces. -/
def pullReal (D : J → I → ℤ) : (J → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun α i := ∑ j, (D j i : ℝ) * α j
  map_add' x y := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' t x := by ext; simp [Finset.mul_sum, mul_left_comm]

/-- Evaluation of the transpose on the character lattice. -/
theorem eval_torusMap {F : Type u} [Field F] (D : J → I → ℤ) (α : J → ℤ) (a : Torus F I) :
    eval α (torusMap D a) = eval (pullChar D α) a := by
  change (∏ j, (∏ i, a i ^ D j i) ^ α j) = ∏ i, a i ^ (∑ j, D j i * α j)
  simp only [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  classical
  generalize (Finset.univ : Finset J) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add, ih]

variable {B : Type}

/-- Sum of restrictions around the twist orbit, evaluated on the fixed split torus. -/
def restrictedNorm (θ : Equiv.Perm B) (r : B → I → ℤ) (β : B) : I → ℤ :=
  ∑ k ∈ Finset.range (Function.minimalPeriod θ β), r (θ^[k] β)

omit [Fintype I] in
/-- On a fixed split torus the orbit sum restricts to the orbit length times one root. -/
theorem restrictedNorm_eq (θ : Equiv.Perm B) (r : B → I → ℤ) (hr : ∀ β, r (θ β) = r β)
    (β : B) : restrictedNorm θ r β = Function.minimalPeriod θ β • r β := by
  have he : ∀ k : ℕ, r (θ^[k] β) = r β := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hr, ih]
  simp [restrictedNorm, he]

/-- Root comparison on the character lattice, allowing both norm and doubled norm. -/
def TwistRoots (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : Finset (I → ℤ)) (S' : Finset (J → ℤ))
    (D : J → I → ℤ) : Prop :=
  5 < ringChar (ResidueField F) ∧ Function.Injective (pullReal D) ∧
  ∃ (B : Type) (_ : Finite B) (θ : Equiv.Perm B) (r : B → I → ℤ),
    (∀ β, r (θ β) = r β) ∧
    (∀ β, ¬ringChar (ResidueField F) ∣ Function.minimalPeriod θ β) ∧
    ∀ α ∈ S', ∃ β, r β ∈ S ∧
      (pullChar D α = restrictedNorm θ r β ∨ pullChar D α = 2 • restrictedNorm θ r β)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {S' : Finset (J → ℤ)} {D : J → I → ℤ}

/-- Each norm or doubled norm gives an ordinary power prime to the residue characteristic. -/
theorem TwistRoots.power (h : TwistRoots F S S' D) (α : J → ℤ) (hα : α ∈ S') :
    ∃ b ∈ S, ∃ m : ℕ, 0 < m ∧ ¬ringChar (ResidueField F) ∣ m ∧
      pullChar D α = m • b ∧ ∀ a : Torus F I, eval α (torusMap D a) = eval b a ^ m := by
  obtain ⟨hp, _, B, hB, θ, r, hr, hm, he⟩ := h
  obtain ⟨β, hβ, hβ'⟩ := he α hα
  let n := Function.minimalPeriod θ β
  have hn : 0 < n := Function.minimalPeriod_pos_iff_mem_periodicPts.mpr
    (θ.injective.mem_periodicPts β)
  have hp' : (ringChar (ResidueField F)).Prime := CharP.prime_ringChar _
  rw [restrictedNorm_eq θ r hr β] at hβ'
  obtain ⟨m, hpos, hunit, heq⟩ : ∃ m : ℕ, 0 < m ∧ ¬ringChar (ResidueField F) ∣ m ∧
      pullChar D α = m • r β := by
    rcases hβ' with h | h
    · exact ⟨n, hn, hm β, h⟩
    · refine ⟨2 * n, Nat.mul_pos (by decide) hn, fun hd => ?_, ?_⟩
      · rcases hp'.dvd_mul.mp hd with h2 | hh
        · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega)) h2
        · exact hm β hh
      · rw [mul_smul, h]
  refine ⟨r β, hβ, m, hpos, hunit, heq, fun a => ?_⟩
  rw [eval_torusMap, heq]
  simp only [eval, Pi.smul_apply, nsmul_eq_mul, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, zpow_mul, zpow_natCast]

/-- The root and radius conclusions for the integral map and the resulting transport and
extraction. Radii here are the sums of the distances of the split coordinates to one. -/
def TwistPullbackStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I J : Type) [Fintype I] [Fintype J]
    (S : Finset (I → ℤ)) (S' : Finset (J → ℤ)) (D : J → I → ℤ), TwistRoots F S S' D →
    let ξ := torusMap (F := F) D
    let d := fun a : Torus F I => ∑ i, residueNormalizedAbsoluteValue F ((a i : F) - 1)
    let d' := fun a : Torus F J => ∑ j, residueNormalizedAbsoluteValue F ((a j : F) - 1)
    Continuous ξ ∧ (∃ b m, RootPullback S S' ξ b m) ∧
    IsRadius d ∧ IsRadius d' ∧ Controls S S' ξ d d' ∧
    (∀ᶠ a in 𝓝 1, (∀ α ∈ S, eval α a ≠ 1) → ∀ α ∈ S', eval α (ξ a) ≠ 1) ∧
    ∀ f c, Expansion S' d' f c → Expansion S d (f ∘ ξ) c ∧
      ∀ g e, Expansion S d g e → GenericEq S (f ∘ ξ) g →
        UniqueModuloError S d → SeparatesConstants F S → c = e

end Langlands.Endoscopy.Weighted.LogGerm
