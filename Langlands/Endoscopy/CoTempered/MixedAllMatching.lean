import Langlands.Endoscopy.CoTempered.MixedAllCharts
import Langlands.Endoscopy.SimultaneousTransfer.SingleTransfer
import Langlands.Endoscopy.SimultaneousTransfer.StableSupport

/-! # Local matching on the principal charts of mixed induction -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedAllMatching
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind MixedReplacement
open PacketTable MixedAmbientFamily MixedComparisonKeys MixedKeyRows MixedAllSource
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open ECR PrincipalCuts MeasureTheory _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis TraceFormula
open Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj Classical
universe u g r i o t v k a uc ul m z
set_option maxHeartbeats 3600000

/-- Local principal matches over a common parameter. Every stable test admits
local source partners. On marked rows require local partners also for every
source test. -/
def Germs {L : Type m} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L]
    {G H : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (M : MatchingData N P S) (marked : Prop) : Prop :=
  ∃ (T : Type z) (_ : TopologicalSpace T) (_ : ZeroDimensionalSpace T)
    (X : OrbitParameter α T) (Y : StableParameter E T),
    let label := fun p : N.rows E => Y.value (E.project p.val.val)
    let row := (M.factors.matching M.sourceConverges M.targetConverges M.reps).row
    let stable := fun p : N.rows E => (S.tests M.targetConverges).orbital p.val
    (∀ p : N.rows E, ∀ i : Regular α, i.val ∈ N.locus E p.val → X.value i.val = label p) ∧
    (∀ y : E.testSpace S.χ, ∀ t : T, ∃ V : Set T, t ∈ V ∧ IsOpen V ∧
      ∃ f : SchwartzBruhat (rationalPoints G), ∀ p, label p ∈ V → row p f = stable p y) ∧
    (marked → ∀ f : SchwartzBruhat (rationalPoints G), ∀ t : T,
      ∃ V : Set T, t ∈ V ∧ IsOpen V ∧ ∃ y : E.testSpace S.χ,
        ∀ p, label p ∈ V → stable p y = row p f)

section
variable (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (R : MixedOperators.RowContext.{u,uc,ul} F E)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (D : B.Transfers.{t,v,k,i,g,r,o,a}) (J : B.Duality)

/-- A pair of principal charts with local solutions over their common datum. -/
inductive AtKeys (marked : Prop) {nn : ℕ} {d : Fin nn → ℕ}
    (Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (a b : Key K) : Prop where
  | mk {hg : (B.P a).group = (B.P b).group}
    {L₀ : Type m} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    {G₀ T₀ : GroupScheme (Spec (CommRingCat.of L₀))}
    [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom] [IsAffineHom G₀.X.hom]
    [IsAffine T₀.X.left] [LocallyOfFiniteType T₀.X.hom] [IsAffineHom T₀.X.hom]
    {α : G₀ ≅ G₀} {Q : Source α} {E₀ : Auxiliary (Iso.refl T₀) (Iso.refl T₀)}
    {S : Stable E₀} {N : NormData α (Iso.refl T₀)} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl a).glGroup.X]
    [SecondCountableTopology (connected (B.group a)).X]
    [SecondCountableTopology (D.gl b).glGroup.X]
    [SecondCountableTopology (connected (B.group b)).X]
    (C : ChartedKeys R.σ R.square R.ψ R.c D Z a b hg M)
    (germs : Germs.{m,z} M marked)
    (levis : ∀ P : RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b,
      KeyChange.HasSourceLevis.{u,ul,t,v,k,i,g,r,o,a,z} (hK R.continuous C P).choose J)

end

/-- Glue local partners on the principal charts. The GL partner is needed at
all sources, while the connected partner at the target is needed only on
marked comparisons. -/
def AllMatchingStatement : Prop :=
  ∀ (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,g,r,o,a,m})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (R : MixedOperators.RowContext.{u,uc,ul} F E)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (D : B.Transfers.{t,v,k,i,g,r,o,a}) (J : B.Duality)
    (marked : Prop) {nn : ℕ} {d : Fin nn → ℕ}
    (Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (x y : Key K),
    AtKeys.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J marked Z x y →
    MixedAllCharts.Charted.{u,g,r,i,o,t,v,k,a,uc,ul,m,z} hK R D J Z x y ∧
      ToGL D x ∧ (marked → FromGL D y)

#check Germs
#check AtKeys
#check AllMatchingStatement
end Langlands.Endoscopy.CoTempered.MixedAllMatching
