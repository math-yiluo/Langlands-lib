import Langlands.Stabilization.Geometric.HeckeTests

/-! # Compact type at all places of the height domain -/

noncomputable section
open Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric
open GeometricTests
attribute [local instance] GeometricTests.partTopology

/-- Projection of a compact group into the chosen compact at infinity,
expressed simultaneously at all infinite places. -/
def GeometricTests.ArchCompact.ContainsProjection {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    (H : ArchCompact Z V) (j : G.Indices V) (K : Subgroup (Z.domain V j)) : Prop :=
  ∀ k : K, ∃ b : H.group j, ∀ w : NumberField.InfinitePlace F, ∀ hw : Sum.inl w ∈ V,
    k.val.val ⟨Sum.inl w,hw⟩ = b.val.val ⟨Sum.inl w,hw⟩

/-- The two-sided compact type condition at infinity gives finite span
under the full compact group, in particular under conjugation. -/
def HeckeCompactTypeStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {V : Finset (Place F)} {ζ : Z.Character} (T : GeometricTests ζ V)
    (H : ArchCompact Z V) (j : G.Indices V) (K : Subgroup (Z.domain V j)),
    IsCompact (K : Set (Z.domain V j)) → H.ContainsProjection j K →
    ∀ f : T.space, SmoothOnDomain Z V f.val → CompactSupportMod Z V f.val → H.FiniteType f.val →
    (Submodule.span ℂ (Set.range fun p : K × K => fun x : Z.domain V j =>
      f.val ⟨j,p.1.val * x * p.2.val⟩)).FG ∧
    (Submodule.span ℂ (Set.range fun k : K => fun x : Z.domain V j =>
      f.val ⟨j,k.val⁻¹ * x * k.val⟩)).FG

end Langlands.Stabilization.Geometric
