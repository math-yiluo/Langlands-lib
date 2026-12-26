import Langlands.Stabilization.Descent.DescentTransfer
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # The auxiliary quotient and the two character comparisons of VII.7.4 -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer DescentRows

universe u v w

/-- At a fixed rational class, the group at the auxiliary places, the
transfers for its quotient representatives, and the action at V. -/
structure DescentAuxiliary {B : Tests.{v,w}} (Y : DescentTerm B)
    {I : Type u} [Group I] [TopologicalSpace I] (ω ωH : I →* ℂˣ)
    (M V : Subgroup I) (U : Type u) [Group U] where
  X : Type u
  [grpX : Group X]
  Z : Subgroup X
  SC : Subgroup X
  j : X →* I
  p : X →* U
  s : U → X
  section_p : Function.RightInverse s p
  identity : s 1 = 1
  kernel : p.ker = Z ⊔ SC
  central : Z ≤ M.comap j
  cover : SC ≤ M.comap j
  dense : Dense ((M ⊔ V ⊔ j.range : Subgroup I) : Set I)
  determines : Y.M.Determines
  aux : U → Matching Y.A B
  T : U → Y.A.Q →ₗ[ℂ] B.Q
  transfer : ∀ t, (aux t).IsTransfer (T t)
  regular : ∀ t, ∀ x : Y.M.regular, x.val ∈ (aux t).regular
  normalize : ∀ t, ∀ x : Y.M.regular, (aux t).coeff ⟨x.val, regular t x⟩ =
    (↑(ωH (j (s t)))⁻¹ : ℂ) • Y.M.coeff x
  ad : V → ∀ x : Y.M.regular, Equiv.Perm (Classes Y.M x)
  covariance : ∀ a x t, Y.M.coeff x (ad a x t).val =
    (↑(ωH a.val)⁻¹ : ℂ) * Y.M.coeff x t.val
  isotypic : ∀ a x t, Y.A.orbital (ad a x t).val Y.f =
    (ω a.val : ℂ) * Y.A.orbital t.val Y.f

attribute [instance] DescentAuxiliary.grpX

namespace DescentAuxiliary

variable {B : Tests.{v,w}} {Y : DescentTerm B} {I : Type u} [Group I] [TopologicalSpace I]
  {ω ωH : I →* ℂˣ} {M V : Subgroup I} {U : Type u} [Group U]
  (L : DescentAuxiliary Y ω ωH M V U)

def rep (t : U) : I := L.j (L.s t)

/-- Weighted term in the inner sum of VII.7.1(3). -/
def summand (t : U) : B.Q :=
  (↑(ω (L.rep t) * Y.weight) : ℂ) • L.T t (Y.A.classOf Y.f)

end DescentAuxiliary

/-- The comparison at V, the character on the auxiliary quotient, and
generation from the given density and openness conditions. -/
def DescentAuxiliaryStatement : Prop :=
  ∀ (B : Tests.{v,w}) (Y : DescentTerm B) (I : Type u) [Group I] [TopologicalSpace I]
    [IsTopologicalGroup I] (ω ωH : I →* ℂˣ) (M V : Subgroup I) (U : Type u) [Group U]
    (L : DescentAuxiliary Y ω ωH M V U),
    (∀ a ∈ M, ω a = ωH a) → IsOpen ((M ⊔ V : Subgroup I) : Set I) →
    M ⊔ V ⊔ Subgroup.closure (Set.range L.rep) = ⊤ ∧
    (∀ a ∈ V, (ω a : ℂ) • Y.value = (ωH a : ℂ) • Y.value) ∧
    (∀ t, L.T t (Y.A.classOf Y.f) = (↑(ωH (L.rep t))⁻¹ : ℂ) • Y.T (Y.A.classOf Y.f)) ∧
    ∃! σ : U →* ℂˣ, (∀ t, σ t = ω (L.rep t) / ωH (L.rep t)) ∧
      ∀ t, L.summand t = (σ t : ℂ) • Y.value

end Langlands.Stabilization.Descent
