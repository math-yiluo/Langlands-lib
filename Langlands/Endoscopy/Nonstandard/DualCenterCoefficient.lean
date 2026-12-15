import Langlands.Endoscopy.Nonstandard.LatticeCoefficient
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum

/-! # The dual Levi center coefficient in simple coroot coordinates -/

noncomputable section

open scoped Classical

namespace Langlands.Endoscopy.Nonstandard

/-- Use the same labels `I` on the two matched simple coroot bases. The scale at
`i` means that `j_*` takes coroot 1 to `b (orbit i)` times coroot 2. -/
structure DualCenterData (Γ I Ω : Type*) [Group Γ] [Finite Γ] [Finite I] [Fintype Ω] where
  act : Γ →* Equiv.Perm I
  orbit : I → Ω
  onto : Function.Surjective orbit
  same : ∀ i j, orbit i = orbit j ↔ ∃ γ, act γ i = j
  levi : Set Ω
  b : Ω → ℚ
  positive : ∀ u, 0 < b u

namespace DualCenterData

variable {Γ I Ω : Type*} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
  (D : DualCenterData Γ I Ω)

/-- Both fixed centers have this coordinate model under the matching. -/
def fixedCenter : Subgroup (I → ℂˣ) where
  carrier := {z | (∀ γ i, z (D.act γ i) = z i) ∧ ∀ i, D.orbit i ∈ D.levi → z i = 1}
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨fun γ i => by simp only [Pi.mul_apply, hx.1 γ i, hy.1 γ i],
      fun i h => by simp only [Pi.mul_apply, hx.2 i h, hy.2 i h, one_mul]⟩
  inv_mem' := by
    intro x hx
    exact ⟨fun γ i => by simp only [Pi.inv_apply, hx.1 γ i],
      fun i h => by simp only [Pi.inv_apply, hx.2 i h, inv_one]⟩

/-- The dimension `a_{M₂}` in this model. -/
def rank : ℕ := Fintype.card ↥(D.leviᶜ)

/-- A common multiplier and the integral powers it produces. -/
structure Clearing where
  n : ℕ
  pos : 0 < n
  power : Ω → ℕ
  eq_mul : ∀ u, (power u : ℚ) = n * D.b u

variable {D}

/-- MW III.6.4, from the second fixed center to the first. -/
def Clearing.jHat (N : D.Clearing) : D.fixedCenter →* D.fixedCenter where
  toFun z := ⟨fun i => z.val i ^ N.power (D.orbit i), by
    refine ⟨fun γ i => ?_, fun i h => ?_⟩
    · dsimp only
      rw [z.property.1 γ i, ← (D.same i (D.act γ i)).2 ⟨γ, rfl⟩]
    · dsimp only
      rw [z.property.2 i h, one_pow]⟩
  map_one' := by ext i; exact congrArg Units.val (one_pow _ : (1 : ℂˣ) ^ _ = 1)
  map_mul' := by intros; ext i; exact congrArg Units.val (mul_pow _ _ _)

/-- `n^(-a_{M₂})` times the order of the kernel. -/
def Clearing.coefficient (N : D.Clearing) : ℚ :=
  ((N.n : ℚ) ^ D.rank)⁻¹ * Nat.card N.jHat.ker

/-- Reading off the common value on each omitted orbit is a group isomorphism. -/
def OrbitCoordinatesStatement {Γ I Ω : Type*} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) : Prop :=
  ∃ e : D.fixedCenter ≃* (↥(D.leviᶜ) → ℂˣ),
    ∀ (z : D.fixedCenter) (i : I) (h : D.orbit i ∉ D.levi),
      e z ⟨D.orbit i, h⟩ = z.val i

/-- The fixed-center isogeny counts each omitted orbit once. -/
def KernelStatement {Γ I Ω : Type*} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) (N : D.Clearing) : Prop :=
  Function.Surjective N.jHat ∧ Finite N.jHat.ker ∧
    Nat.card N.jHat.ker = ∏ u : ↥(D.leviᶜ), N.power u

/-- The normalized order is independent of the denominator clearing. -/
def CoefficientStatement {Γ I Ω : Type*} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) (N : D.Clearing) : Prop :=
  N.coefficient = (∏ u : ↥(D.leviᶜ), D.b u) ∧ ∀ N' : D.Clearing, N.coefficient = N'.coefficient

/-- Given the full and Levi fixed-lattice products, identify the coefficient
and allow substitution in the scalar relation of MW VII.9.2. -/
def LatticeComparisonStatement {Γ I Ω : Type*} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) (N : D.Clearing) {A B : BasedDatum} {ψ : Isogeny A B}
    (ρ : CommonAction ψ Γ) (M : LeviPair ρ) : Prop :=
  (ρ.index Set.univ Set.univ = (∏ u : Ω, D.b u) ∧
    ρ.index M.first M.second = ∏ u : D.levi, D.b u) →
  N.coefficient = ρ.coefficient M ∧
    ∀ s₁ s₂ : ℂ, s₁ = (ρ.coefficient M : ℂ) * s₂ ↔ s₁ = (N.coefficient : ℂ) * s₂

namespace Swap

/-- A fixed Levi simple coroot and two exchanged simple coroots outside it. -/
def data : DualCenterData (Equiv.Perm Bool) (Option Bool) Bool where
  act := {
    toFun := fun σ => σ.optionCongr
    map_one' := by ext i; cases i <;> rfl
    map_mul' := by intros; ext i; cases i <;> rfl }
  orbit := Option.isSome
  onto := by rintro (_ | _); exact ⟨none, rfl⟩; exact ⟨some true, rfl⟩
  same := by
    intro i j
    constructor
    · cases i with
      | none => cases j; exact fun _ => ⟨1, rfl⟩; simp
      | some a =>
        cases j with
        | none => simp
        | some b =>
          intro _
          refine ⟨Equiv.swap a b, ?_⟩
          change some (Equiv.swap a b a) = some b
          rw [Equiv.swap_apply_left]
    · rintro ⟨σ, rfl⟩
      cases i <;> rfl
  levi := {false}
  b := fun u => if u then 2 / 3 else 5
  positive := by intro u; cases u <;> norm_num

def three : data.Clearing where
  n := 3
  pos := by decide
  power := fun u => if u then 2 else 15
  eq_mul := by intro u; cases u <;> norm_num [data]

def six : data.Clearing where
  n := 6
  pos := by decide
  power := fun u => if u then 4 else 30
  eq_mul := by intro u; cases u <;> norm_num [data]

/-- A single omitted orbit gives a single factor, despite the two labels. -/
def TestStatement : Prop :=
  data.rank = 1 ∧ Nat.card three.jHat.ker = 2 ∧ Nat.card six.jHat.ker = 4 ∧
    three.coefficient = 2 / 3 ∧ six.coefficient = three.coefficient

end Swap

end DualCenterData
end Langlands.Endoscopy.Nonstandard
