import Langlands.Endoscopy.Generic.WeylRows

/-! # Truncated stable weights for Weyl integration -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace Filter WeylRows _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- A stable cut contained in the regular locus and clopen on the full
Cartans turns a locally constant stable weight into a regular weight. -/
def TruncatedWeightStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (_ : Cartans H) (U : Set (Space H)) (b : Space H → ℂ), IsConnectedReductive H →
    (∀ y ∈ U, Regular H y) →
    (∀ x, Regular H x → IsClopen {v : Cartan H x | v.val ∈ U}) →
    (∀ y z, z ∈ stable H K y → (y ∈ U ↔ z ∈ U)) →
    (∀ w, Regular H w → ∀ᶠ v in 𝓝 w, b v = b w) →
    (∀ w v, Regular H w → Regular H v → v ∈ stable H K w → b v = b w) →
    RegularWeight K H (U.indicator b)

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.TruncatedWeightStatement
