import Langlands.Endoscopy.LieTrace.OrbitalEscape
import Langlands.Endoscopy.LieTrace.SliceDescent

/-! # Adjoint slices and tangent shifts preserving a compact open subgroup -/

namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
  _root_.Topology
universe u

/-- Near `z`, a symmetry preserving `M` moves each point to an arbitrarily small part
of the affine slice through `z` parallel to a complement of the orbit tangent space. -/
def LevelSliceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ Γ : Set (Space G ≃ₜ+ Space G), (∀ g : rationalPoints G, ∃ k ∈ Γ, ∀ y, k y = g • y) →
    ∀ (z : Space G) (W : Submodule F (Space G)), IsCompl (LieAlgebra.ad F (Space G) z).range W →
    ∀ (M : CosetLevel (Space G)) (U : Set (Space G)), U ∈ 𝓝 0 →
    ∀ᶠ y in 𝓝 z, ∃ k, LevelSymmetry Γ M k ∧
      k y ∈ (fun w => z + w) '' ((W : Set (Space G)) ∩ U)

/-- A small multiple of an orbit tangent vector is realized modulo the same multiple
of `M`, uniformly for points in a neighborhood of `z`. -/
def LevelShiftStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ Γ : Set (Space G ≃ₜ+ Space G), (∀ g : rationalPoints G, ∃ k ∈ Γ, ∀ y, k y = g • y) →
    ∀ (z : Space G) (M : CosetLevel (Space G)) (t : Space G),
    t ∈ (LieAlgebra.ad F (Space G) z).range →
    ∃ U ∈ 𝓝 z, ∀ᶠ a : F in 𝓝 0, ∀ s ∈ U, ∃ k, LevelSymmetry Γ M k ∧
      ∃ m ∈ M.group, k s = s + a • (t + m)

end Langlands.Endoscopy.LieTrace
