import Langlands.Endoscopy.Parameter.LocalGL

namespace Langlands.Endoscopy.Parameter

universe u

/-- Trivial Arthur action reduces the formula to restriction. Every tempered
L-representative arises this way by inflation. -/
def TemperedSpecializationStatement (k : LocalKind) (W : Type u) [Group W]
    [TopologicalSpace W] [IsTopologicalGroup W] (N : ℕ) (ν : WeilNorm W) : Prop :=
  (∀ ψ : ARep k W N, TemperedA ψ →
    associatedHom ν ψ.val = restrictHom ψ.val ∧
    ∃ h : IsL (restrictHom ψ.val), TemperedL (k := k) ⟨restrictHom ψ.val, h⟩) ∧
  (∀ φ : LRep k W N, TemperedL φ →
    ∃ h : IsA (inflateHom φ.val), TemperedA (k := k) ⟨inflateHom φ.val, h⟩ ∧
      associatedHom ν (inflateHom φ.val) = φ.val)

end Langlands.Endoscopy.Parameter
