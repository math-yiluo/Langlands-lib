import Langlands.Stabilization.Geometric.OrbitalRegularity
import Langlands.Stabilization.Geometric.OrbitalNormalizations
import Langlands.Stabilization.Geometric.RegularConjugation

/-! # Stable orbital interpolation and inner conjugation relations -/

noncomputable section
open Langlands.Global
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric
open GeometricTests
attribute [local instance] partTopology

/-- On a space with the regular orbital normalization, stable linear forms
are exactly the pointwise limits of linear combinations of regular stable
sums. These combinations can interpolate on any finite-dimensional test
subspace, and all stable forms kill smooth inner differences. -/
def OrbitalInnerInvarianceStatement : Prop :=
  OrbitalRegularityStatement.{u} → RegularConjugationStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {V : Finset (Place F)} {ζ : Z.Character} {T : GeometricTests ζ V}
    (D : DistributionBasis ζ V T), T.ApproximatesSmooth →
    (∀ f : T.space, SmoothOnDomain Z V f.val ∧ CompactSupportMod Z V f.val) →
    (∀ {c : ζ.OrbitalClass V} {j : G.Indices V} {x : Z.domain V j}
      {m : OrbitalLift.QuotientMeasure x} {a : ℂˣ},
      D.OrbitalRatio c m a → T.RespectsInner j (D.invariant (D.orbital c))) ∧
    (D.RegularNormalization →
      let W := Submodule.span ℂ (Set.range D.regularStableSum)
      (∀ f : T.space, (∀ j, (fun x => f.val ⟨j,x⟩) ∈ T.innerDifferences j) →
        f ∈ D.stablyNull) ∧
      ∀ d : T.space →ₗ[ℂ] ℂ,
        (D.stablyNull ≤ LinearMap.ker d ↔
          ∀ E : Submodule ℂ T.space, FiniteDimensional ℂ E →
            ∃ l ∈ W, ∀ f ∈ E, l f = d f) ∧
        (D.stablyNull ≤ LinearMap.ker d ↔
          (fun f => d f) ∈ closure ((fun l : T.space →ₗ[ℂ] ℂ => fun f => l f) '' (W : Set _))))

end Langlands.Stabilization.Geometric
