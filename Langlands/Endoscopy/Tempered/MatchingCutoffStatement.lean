import Langlands.Endoscopy.Tempered.RationalChartStatement
import Langlands.Endoscopy.Tempered.QuasiSplitRowsStatement
import Langlands.Endoscopy.Tempered.OrdinaryFactorNeighborhoodStatement
import Langlands.Endoscopy.Tempered.OrdinaryCutoffStatement
import Langlands.Endoscopy.Tempered.SmallStableStatement

/-! # Small logarithms on both sides of a matching relation -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace KernelRows ChartRows Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Topology

/-- A rational logarithm whose orbit meets the indicated set, together
with the exponential pair at the translated point. -/
def ChartRows.LogNear {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (V : Set (Space H)) (h : rationalPoints H) : Prop :=
  ∃ y, IsLieExponential H y h ∧ ∃ t : rationalPoints H,
    t⁻¹ • y ∈ V ∧ IsLieExponential H (t⁻¹ • y) (t⁻¹ * h * t)

/-- A hit by a small group test on either side yields an endoscopic
logarithm small up to rational conjugacy. -/
def MatchingCutoffStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), IsConnectedReductive G → IsConnectedReductive S →
    IsConnectedReductive H →
    (∀ (h : rationalPoints H) (g : rationalPoints G), Matching C h g →
      ∀ x, IsLieExponential G x g → ∃ y, IsLieExponential H y h ∧
        Nonempty (C.Diagram y x) ∧ QuasiSplitRow C h) ∧
    ∀ V ∈ 𝓝 (0 : Space H),
      (∀ᶠ h' in 𝓝 (1 : rationalPoints H), ∀ h ∈ groupClass H h',
        QuasiSplitRow C h → LogNear H V h) ∧
      ∀ (D : OrdinaryData G H), OrdinaryGeometry C D → OrdinaryFinite K D →
      (ordinarySource K D).AdmitsCutoffs (ordinaryTarget K D) → KernelRows.Homogeneous D →
      ∀ᶠ g in 𝓝 (1 : rationalPoints G), ∀ h, Matching C h g → LogNear H V h

end Langlands.Endoscopy.Tempered
