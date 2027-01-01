import Langlands.Endoscopy.Generic.PrincipalRegular

/-! # Nonvanishing of principal regular coefficients from bounded transfers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis Filter ECR
open scoped Topology

universe u v w i g r o t a l h y j

/-- At arbitrarily large target levels, one source test with nonzero trace has
an allowed transfer in a fixed finite family. The coordinate bound is relative
to the source trace, so no choice of scale for the matched pair is required. -/
def RegularChart.Detects {G : Type l} {H : Type h} [TopologicalSpace G] [TopologicalSpace H]
    {Y : Type y} [TopologicalSpace Y] {J : Type j} (B : RegularChart H Y J)
    (M : SchwartzBruhat G → SchwartzBruhat H → Prop) (D : Distribution G) : Prop :=
  ∃ (m : ℕ) (y : Fin m → SchwartzBruhat Y) (C : ℝ), ∃ᶠ n in atTop,
    ∃ (f : SchwartzBruhat G) (q : Fin m → ℂ), D f ≠ 0 ∧
      (∀ i, ‖q i‖ ≤ ‖D f‖ * C) ∧ M f (∑ i, q i • B.chart n (y i))

/-- A cofinal family of bounded transfers suffices to detect every regular
coefficient when the connected limit is invariant under transitive adjoint tests. -/
def PrincipalDetectionStatement : Prop :=
  ∀ {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : Parameter.{u,v,w,i} C}
    (packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P) (L : Principal.{u,v,w,i,g,r,t,a} S P)
    {G : Type l} {H : Type h} [TopologicalSpace G] [TopologicalSpace H]
    (R : PrincipalTests L G H) (D : Distribution G) (T : Distribution H)
    {Y : Type y} [TopologicalSpace Y] {J : Type j} [Fintype J]
    (B : RegularChart H Y J) (b : J → ℂ),
    R.Realizes packet D T → ECR1Statement packet L → B.HasLimit T b →
    LinearIndependent ℂ B.regular → B.AdjointTests R.Matches → B.Detects R.Matches D →
    ∀ j, b j ≠ 0

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.PrincipalDetectionStatement
