import Langlands.Endoscopy.Tempered.OrdinaryDilationStatement

/-! # Uniform control of the two fibers of an ordinary Lie comparison -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace KernelRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

/-- Arbitrarily small source and target neighborhoods suffice to meet all the
orbits of a related pair selected by one clopen target cutoff at zero. The
cutoff is constant on stable classes and retains all sufficiently small sources. -/
def OrdinaryCutoffStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (K : Type) [Field K] [Algebra F K] (D : OrdinaryData G H),
    OrdinaryFinite K D → (ordinarySource K D).AdmitsCutoffs (ordinaryTarget K D) →
    KernelRows.Homogeneous D →
    ∀ U ∈ 𝓝 (0 : Space G), ∀ V ∈ 𝓝 (0 : Space H),
      ∃ A ∈ 𝓝 (0 : Space G), ∃ B ∈ 𝓝 (0 : Space H), IsClopen B ∧
        ∀ y ∈ D.rows, (∀ z ∈ stable H K y, z ∈ B ↔ y ∈ B) ∧
          ∀ x, D.image y x →
            ((∃ g : rationalPoints G, g⁻¹ • x ∈ A) → y ∈ B) ∧
            (y ∈ B → (∃ g : rationalPoints G, g⁻¹ • x ∈ U) ∧
              ∀ z ∈ stable H K y, ∃ h : rationalPoints H, h⁻¹ • z ∈ V)

end Langlands.Endoscopy.Tempered
