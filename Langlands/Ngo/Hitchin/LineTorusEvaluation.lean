import Langlands.Ngo.Hitchin.CameralTorusChart
import Langlands.Ngo.Hitchin.TorusChartBaseChange
import Langlands.Ngo.Hitchin.TorusEvaluation
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Extending the twisted cameral chart over the whole curve -/

noncomputable section
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- A line twist of regular cameral evaluation, pulled back to a family with
schematically dense regular locus, extends to a natural evaluation on all
frames. The deck transformation law holds on all tests. -/
def LineTorusEvaluationStatement : Prop :=
  ∀ {B₀ B : Scheme.{u}} {X₀ : Over B₀} (X : Over B) (q : X.left ⟶ X₀.left)
    {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {I : Type w} [Finite I]
    {N : Type z} [AddCommGroup N] {R : RootDatum I M N} {Θ : Type v} [Group Θ]
    {ρ : EtaleRightTorsor X₀.left Θ} {δ : Θ →* R.Aut} {f : X₀.left ⟶ Spec (.of k)}
    {U : ToralTwist f ρ δ} {P₀ : Over X₀.left} (s : ρ.F.obj (op P₀))
    {Jc : CommGroupScheme U.base.bundle.left} (e : Cameral.Evaluation U Jc.toGrp)
    (he : e.Regular) {d : ToralDilation k R} (E : U.Dilation d) (D : LineBundle X₀.left)
    {σ : Dilation ((Over.map U.base.bundle.hom).obj Jc.X)}
    (h : GroupDilation Jc.toGrp (.ofGm E.baseAction) σ),
  let J₀ := h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)
  ∀ H₀ : RegularTorusChart (E.twistedRegular D) (E.twistedCover D) P₀ J₀ M,
  (cameralTorusChart s e he).IsLineTwist E D h H₀ →
  let p := pullback.fst (E.twistedBase D).hom q
  let C := (Over.pullback q).obj (E.twistedBase D)
  let π := (Over.pullback q).map (E.twistedCover D)
  let P := (Over.pullback q).obj P₀
  let rs := p ⁻¹ᵁ E.twistedRegular D
  let J := (CommGroupScheme.baseChange p).obj J₀
  let H := H₀.pullback q
  ∀ [Flat π.left] [Etale P.hom] [Flat J.X.hom] {A : Over B} (a : Parameter X C A)
    [QuasiCompact (regularOpen X rs a).ι] [IsSchemeTheoreticallyDominant (regularOpen X rs a).ι]
    {L : GroupScheme X.left} (Z : DeckSections P L (weylAction δ))
    (α : SchemeAction L ((Over.pullback q).obj (E.twistedSpace D))) (hπ : α.IsInvariant π),
    H.RespectsDeck δ Z α hπ →
    ∃! ev : TorusEvaluation X π P J M a, ev.RespectsDeck δ Z α hπ ∧ ev.Extends H

end Langlands.Ngo.Hitchin
