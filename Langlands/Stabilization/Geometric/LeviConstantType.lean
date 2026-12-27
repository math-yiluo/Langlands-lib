import Langlands.Stabilization.Geometric.LeviConstantSupport

/-! # Finite compact type of the normalized Levi constant term -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricTests LeviInduction
attribute [local instance] partTopology GlobalCentralTorus.domain_group

/-- The two-sided compact type condition on a single component. -/
def GeometricTests.ArchCompact.FiniteTypeAt {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    (K : ArchCompact Z V) (j : G.Indices V) (f : Z.domain V j → ℂ) : Prop :=
  ∃ E : Submodule ℂ (K.group j × K.group j → ℂ), E.FG ∧
    ∀ x : Z.domain V j, (fun p : K.group j × K.group j =>
      f (p.1.val * x * p.2.val)) ∈ E

/-- The two archimedean compact groups agree with the inclusion and the
compact averaging group up to a factor centralizing the source compact. -/
def LeviInduction.Integration.CompatibleAt {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} {I : LeviInduction A} (D : I.Integration)
    (i : I.M.G.Index) (L : ArchCompact I.M.Z I.M.V) (T : ArchCompact A.Z A.V) : Prop :=
  let S := L.group (I.M.G.indices I.M.V i)
  let H := T.group (A.G.indices A.V (I.embedding.index i))
  (∀ s : S, (Integration.inclusion i s.val).val ∈ H) ∧
  ∀ k : D.K i, ∃ b : H, ∃ d : I.targetAt i, k.val = d * b.val ∧
    ∀ s : S, Commute d (Integration.inclusion i s.val).val

/-- The normalized integral has finite two-sided archimedean compact type
on the chosen source component. -/
def LeviConstantTypeStatement : Prop :=
  LeviConstantSupportStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (i : I.M.G.Index)
    (h : UnipotentRadicalCellsStatement.{u}) (f : A.T.space)
    (L : ArchCompact I.M.Z I.M.V) (T : ArchCompact A.Z A.V),
    D.CompatibleAt i L T → SmoothOnDomain A.Z A.V f.val →
    CompactSupportMod A.Z A.V f.val → T.FiniteType f.val →
    L.FiniteTypeAt (I.M.G.indices I.M.V i) (D.value i h f)

end Langlands.Stabilization.Geometric
