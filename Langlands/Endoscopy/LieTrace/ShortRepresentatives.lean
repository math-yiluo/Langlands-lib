import Langlands.Endoscopy.LieTrace.CartanHeight
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeights

/-! # Short representatives for orbits meeting a compact set -/

namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel HarishChandraSchwartz
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances
universe u

/-- On a fixed Cartan the logarithmic height modulo the centralizer grows at
most linearly in the logarithmic discriminant scale. -/
def ShortRepresentativesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    Pairing G → ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (ρ : MatrixRepresentation G n) (x : Space G), Regular G x →
    ∀ K : Set (Space G), IsCompact K →
    ∃ c : ℝ, 0 < c ∧ ∀ z : Cartan G x, Regular G z.val →
      ∀ g : rationalPoints G, g⁻¹ • z.val ∈ K →
        ∃ t : torus G x, rationalHeight (F := F) ρ (t.val * g) ≤ c * logScale z.val

end Langlands.Endoscopy.LieTrace
