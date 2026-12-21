import Langlands.Endoscopy.SimultaneousTransfer.Source

/-! # Uniform support modulo the neutral centralizer of a twisted semisimple point -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.Endoscopy.SimultaneousTransfer
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Endoscopy.Weighted.Unramified

universe u

/-- In the centralizer slice at `s`, let the variable approach an element
whose ordinary conjugacy class has the identity in its closure. -/
def UniformOuterSupportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (θ : G ≅ G) (s : rationalPoints G) (m : SemisimpleModel θ s),
    IsConnectedReductive G → FiniteGeometricOuterOrder θ →
    ∀ u : rationalPoints G, u ∈ (rationalTwist θ).centralizer s →
    1 ∈ closure (Set.range (fun g : rationalPoints G => g⁻¹ * u * g)) →
    ∀ K : Set (rationalPoints G), IsCompact K →
      ∃ T : Set (LeftQuotient (neutralPoints m.i)), IsCompact T ∧
        ∀ᶠ v in 𝓝 u, v ∈ (rationalTwist θ).centralizer s →
          ∀ g, (rationalTwist θ).conj g (v * s) ∈ K → leftQuotientMap (neutralPoints m.i) g ∈ T

end Langlands.Endoscopy.Weighted.Unramified
