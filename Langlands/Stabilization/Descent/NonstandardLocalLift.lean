import Langlands.Stabilization.Descent.NonstandardGerm

/-! # Isolating the distinguished rational class in local descent -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard.Local

open Global Endoscopy.Nonstandard Endoscopy.SimultaneousTransfer Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {v : Place F} {A B : LocalPin v}
  {T : Triple A B} {dg : AmbientHaar A} {dh : AmbientHaar B}

namespace Data

variable (D : Data T dg dh) (p : NilParameter A) (q : NilParameter B)

/-- Vanishing of the separate rational orbital integrals on all rows near zero. -/
def rationalKernel : Submodule ℂ (tests A) where
  carrier := {f | ∀ᶠ c in 𝓝 (0 : ℝ), ∀ r : Row T dg dh, r.AtValue p q c →
    ∀ i, (r.left.orbit i).form (D.first r i) f = 0}
  zero_mem' := Eventually.of_forall fun _ _ _ _ => map_zero _
  add_mem' := by
    intro _ _ hf hg
    filter_upwards [hf, hg] with _ h k r hr i
    rw [map_add, h r hr i, k r hr i, add_zero]
  smul_mem' := by
    intro a _ hf
    filter_upwards [hf] with _ h r hr i
    rw [map_smul, h r hr i, smul_zero]

/-- Vanishing of the sums of rational orbital integrals on those rows. -/
def stableKernel : Submodule ℂ (tests A) where
  carrier := {f | ∀ᶠ c in 𝓝 (0 : ℝ), ∀ r : Row T dg dh, r.AtValue p q c →
    r.left.form (D.first r) f = 0}
  zero_mem' := Eventually.of_forall fun _ _ _ => map_zero _
  add_mem' := by
    intro _ _ hf hg
    filter_upwards [hf, hg] with _ h k r hr
    rw [map_add, h r hr, k r hr, add_zero]
  smul_mem' := by
    intro a _ hf
    filter_upwards [hf] with _ h r hr
    rw [map_smul, h r hr, smul_zero]

abbrev InvariantGerm := ↥(tests A) ⧸ D.rationalKernel p q
abbrev StableGerm := ↥(tests A) ⧸ D.stableKernel p q

/-- Local inputs for the distinguished class. The component action is on
the invariant quotient. The distinguished transfer is stabilization. -/
structure Branches where
  aux : Tests.{0,0}
  Y : Type
  [finite : Fintype Y]
  base : Y
  Γ : Type
  [group : Group Γ]
  act : Γ →* Module.End ℂ (D.InvariantGerm p q)
  descend : aux.Q →ₗ[ℂ] D.InvariantGerm p q
  fixed : ∀ x, (∀ γ, act γ x = x) → x ∈ LinearMap.range descend
  transfer : Y → aux.Q →ₗ[ℂ] D.StableGerm p q
  identity : ∀ t f, descend t = (D.rationalKernel p q).mkQ f →
    transfer base t = (D.stableKernel p q).mkQ f

attribute [instance] Branches.finite Branches.group

variable {D p q} (R : D.Branches p q)

/-- Pairwise separation by operators acting by scalars on each branch.
The scalars at the distinguished branch and the specified branch differ. -/
def Branches.Separates : Prop :=
  ∀ y, y ≠ R.base → ∃ (m : Module.End ℂ R.aux.Q) (a : R.Y → ℂ),
    a R.base ≠ a y ∧ ∀ i t, R.transfer i (m t) = a i • R.transfer i t

end Data

/-- Stabilization on germs is a quotient, and under local separation the
distinguished branch admits a section killing every other branch. -/
def NonstandardLocalLiftStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (A B : LocalPin v)
    (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B)
    (D : Data T dg dh) (p : NilParameter A) (q : NilParameter B),
    (∃ π : D.InvariantGerm p q →ₗ[ℂ] D.StableGerm p q, Function.Surjective π ∧
      (∀ f, π ((D.rationalKernel p q).mkQ f) = (D.stableKernel p q).mkQ f) ∧
      ∀ R : D.Branches p q, R.transfer R.base = π.comp R.descend) ∧
    ∀ R : D.Branches p q, Subsingleton R.Γ → R.Separates →
      ∃ s : D.StableGerm p q →ₗ[ℂ] R.aux.Q, (R.transfer R.base).comp s = LinearMap.id ∧
        ∀ y, y ≠ R.base → (R.transfer y).comp s = 0

end Langlands.Stabilization.Descent.Nonstandard.Local
