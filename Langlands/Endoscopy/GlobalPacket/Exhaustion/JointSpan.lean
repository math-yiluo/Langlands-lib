import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-! # Joint infinite tests and the kernel of the packet trace table -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe a b p q

/-- Keep the finite test and level fixed in each chart. The generators in
that chart are separated tests and elements of the joint trace kernel. -/
def JointSpanStatement : Prop :=
  ∀ {E : Type b} [AddCommGroup E] [Module ℂ E] {I : Type p} {J : Type q} [Finite J]
    (A : I → Type a) [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, IsTopologicalAddGroup (A i)]
    [∀ i, ContinuousConstSMul ℂ (A i)]
    (test : ∀ i, A i →ₗ[ℂ] E) (table : ∀ i, A i →L[ℂ] (J → ℂ)) (W : ∀ i, Set (A i)),
    let B := fun i => closure (Submodule.span ℂ (W i) : Set (A i))
    Submodule.span ℂ {f | ∃ i, ∃ b ∈ B i, test i b = f} = ⊤ →
    Submodule.span ℂ {f | ∃ i, ∃ b ∈ B i, test i b = f ∧ (b ∈ W i ∨ table i b = 0)} = ⊤

end Langlands.Endoscopy.GlobalPacket.Exhaustion
