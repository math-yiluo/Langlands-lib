import Langlands.Cohomology.ArtinComparison.ComplexClosedQuotient
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationPullback
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorUnitSections
import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic

/-! # Coherence detected by closed analytic direct image -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.SheafOfModules.TensorOver (isCoherent_iff)

namespace Langlands.Cohomology.ArtinComparison

/-- If the holomorphic scalar sheaf of the source of a closed immersion is coherent,
coherence of the analytic direct image implies coherence of the original module. -/
def ComplexAnalyticClosedCoherenceStatement : Prop :=
  ∀ {X Y : Over (Spec (.of ℂ))} (i : X ⟶ Y) [IsClosedImmersion i.left]
    (F : SheafOfModules.{0} (complexHolomorphicRings X)),
    (SheafOfModules.unit (complexHolomorphicRings X)).IsCoherent →
      ((complexModulePushforward i).obj F).IsCoherent → F.IsCoherent

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the direct image has finite presentation and identifies with the
original module by the counit. Tensoring with the coherent scalar unit gives coherence. -/
theorem complexAnalyticClosedCoherence : ComplexAnalyticClosedCoherenceStatement := by
  intro X Y i hi F hO hF
  let G := (complexModulePushforward i).obj F
  let H := (complexModulePullback i).obj G
  have : G.IsCoherent := hF
  have : G.IsFinitePresentation := isFinitePresentation_of_isCoherent G
  have : H.IsFinitePresentation :=
    Stacks.SheafOfModules.modulePullback_isFinitePresentation (complexRingedSpaceMap i) G
  have : (SheafOfModules.unit (structureSheafRing (complexRingedSpace X))).IsCoherent := hO
  have hTensor := SheafOfModules.tensorSheaf_isCoherent_of_isFinitePresentation
    (complexRingedSpace X) H (SheafOfModules.unit (structureSheafRing (complexRingedSpace X)))
  let P := fullyFaithfulComplexModulePushforward i
  have := P.full
  have := P.faithful
  let adj := complexModulePullbackPushforwardAdjunction i
  let e : H ≅ F := asIso (adj.counit.app F)
  let e' := SheafOfModules.tensorSheafUnitRightIso (complexRingedSpace X) H ≪≫ e
  exact (isCoherent_iff F).2
    ((Stacks.SheafOfModules.coherentModules (complexHolomorphicRings X)).prop_of_iso
      e' ((isCoherent_iff _).1 hTensor))

end Langlands.Cohomology.ArtinComparison
