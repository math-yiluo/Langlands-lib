import Langlands.Endoscopy.Archimedean.PaleyWienerChange

/-! # Orthogonal coordinates in infinitesimal character blocks -/

noncomputable section
open scoped NNReal InnerProductSpace

namespace Langlands.Endoscopy.Archimedean.PW

/-- Inner product data for elliptic distributions at a fixed Levi. The blocks
are indexed by infinitesimal characters and `dim` counts twist variables. -/
structure Blocks (X V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  dim : ℕ
  size : X → ℝ≥0
  subspace : X → Submodule ℂ V
  perp : ∀ x y, x ≠ y → ∀ u ∈ subspace x, ∀ v ∈ subspace y, ⟪u, v⟫_ℂ = 0
  finite : ∀ x, Module.Finite ℂ (subspace x)
  width : ℕ
  rank_le : ∀ x, Module.finrank ℂ (subspace x) ≤ width

namespace Blocks

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- An orthogonal basis compatible with the blocks. Its vectors need not
have unit norm, but their norms take only finitely many values. -/
structure Coordinates (D : Blocks X V) (I : Type*) where
  basis : Module.Basis I ℂ V
  label : I → X
  mem : ∀ i, basis i ∈ D.subspace (label i)
  perp : ∀ i k, i ≠ k → ⟪basis i, basis k⟫_ℂ = 0
  lengths : Set.Finite (Set.range fun i => ‖basis i‖)

namespace Coordinates

variable {D : Blocks X V} {I : Type*} (a : D.Coordinates I)

/-- The Paley–Wiener index set in these coordinates. -/
def data : Data I where
  dim _ := D.dim
  maxDim := D.dim
  dim_le _ := le_rfl
  size i := D.size (a.label i)

/-- Linearly evaluate an unrestricted family of functions on any distribution
by its expansion in the chosen basis. -/
def extend (f : a.data.Family) : V →ₗ[ℂ] (Parameter D.dim → ℂ) :=
  a.basis.constr ℂ f

end Coordinates
end Blocks

/-- Changing the basis of distributions preserves the Paley–Wiener space and
its topology, and preserves evaluation against every distribution. -/
def PaleyWienerBasisStatement : Prop :=
  ∀ {X V I J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : Blocks X V) (a : D.Coordinates I) (b : D.Coordinates J),
    ∃ e : a.data.Space ≃L[ℂ] b.data.Space, ∀ f,
      b.extend (b.data.read (e f)) = a.extend (a.data.read f)

end Langlands.Endoscopy.Archimedean.PW
