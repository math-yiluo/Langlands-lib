import Langlands.Endoscopy.Classification.LocalPrincipalMatrixRays
import Langlands.Endoscopy.CoTempered.MixedImageFamily

/-! # Matrix chambers for the projected mixed source -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts
open SimultaneousTransfer Langlands.GroupScheme TwistedAubert HarmonicAnalysis
open Langlands.GeneralLinear MixedSourceLevis
open scoped Classical PointInstances
set_option autoImplicit false
set_option maxHeartbeats 6400000
universe u v w i g r o a b d

namespace MixedSourceLevis
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {y x : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H}
    {Z : D.OrderedCuts x 0} {e : Z.rows.Relabel (D.packetRows x 0)}
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L}
    {N : NormData α (Iso.refl T)} (M : Rational.MatchingData N P S)
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X]

/-- The actual twisted cut and a fixed central block scalar. -/
def CutLevi.MatrixRay {s : Cuts x.G.degree} (R : CutLevi Y s)
    (e : OrbitModel (D.gl x).glGroup (D.gl x).twist α)
    (a : Subgroup.center R.M.X) (X : ℕ → Set R.M.X) : Prop :=
  letI := H.topology
  letI := H.valuativeRel
  letI := H.localField
  let A := Aubert.ActualCutComplex.shape s
  let v := ValuativeRel.valuation E.Carrier
  Function.Involutive (D.gl x).twist ∧
  (∀ g, Y.X.θ g ∈ A.oppositeUnipotentSubgroup E.Carrier ↔ g ∈ A.oppositeUnipotentSubgroup E.Carrier) ∧
  (∀ j : ℕ, 0 < j → ∀ g, Y.X.θ g ∈ rankPrincipalLevel E.Carrier x.G.degree j ↔
    g ∈ rankPrincipalLevel E.Carrier x.G.degree j) ∧
  ∃ c : Fin A.length → E.Carrierˣ,
    R.e a.val = A.blockScalarLevi E.Carrier c ∧
    Y.X.θ (A.blockScalar E.Carrier c) = A.blockScalar E.Carrier c ∧
    (∀ i j, i < j → v (c i : E.Carrier) < v (c j : E.Carrier)) ∧
    MatrixPowers G R.data e true A Y.target.symm.toMonoidHom c X

/-- The same central scalars and matrix chambers serve all tests on a fixed cut.
The ordinary indices range over the Weyl labels for this cut alone. -/
def MatrixRays (cut : ∀ s, reflect s = s → CutLevi Y s) : Prop :=
  ∀ s hs, ∃ (a : Subgroup.center (cut s hs).M.X)
    (w : ∀ j : Indices.{u,max g b} x.G s,
      Subgroup.center (Z.ordinaryChart e (label x.G s j.down.val)).levi.X)
    (X : ℕ → Set (cut s hs).M.X)
    (T : ∀ j : Indices.{u,max g b} x.G s, ℕ → Set (Z.ordinaryChart e (label x.G s j.down.val)).levi.X)
    (χ : Indices.{u,max g b} x.G s → ℂˣ),
    (cut s hs).MatrixRay C.sourceModel a X ∧
    (∀ j : Indices.{u,max g b} x.G s, Ordinary.MatrixRay.{g,r,b,b}
      (ordinaryDescent Z e (label x.G s j.down.val)) J.targetModel (w j) (T j)) ∧
    ∀ᶠ n : ℕ in atTop,
      let R := (cut s hs).data
      let Q := fun j : Indices.{u,max g b} x.G s => (ordinaryDescent Z e (label x.G s j.down.val)).data
      PinnedChambers N C.sourceModel J.targetModel (R.chart.i '' X n)
        (fun j => (Q j).chart.i '' (T j n)) ∧
      ∀ j, CentralRay M C J R (Q j) (X n) (T j n) a (w j) (χ j) n

end MixedSourceLevis

/-- Test-independent matrix coordinates imply the joint support and level condition
for the mixed source at arbitrary keys. -/
def MixedMatrixRaysStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {y x : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H}
    {Z : D.OrderedCuts x 0} {e : Z.rows.Relabel (D.packetRows x 0)}
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L}
    {N : NormData α (Iso.refl T)} (M : Rational.MatchingData N P S)
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X]
    (cut : ∀ s, reflect s = s → CutLevi Y s),
    MatrixRays (Z := Z) (e := e) M C J cut → RationalRays (Z := Z) (e := e) M C J cut

namespace MixedImageFamily
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open ECR MixedReplacement PacketTable MixedComparisonKeys PrincipalCuts MeasureTheory
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open SimultaneousTransfer HarmonicAnalysis TraceFormula
open Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj
open scoped Classical
open TwistedAubert MixedSourceLevis MixedKeyRows
open MixedPrincipalImage MixedAmbientFamily MixedComparisonKeys MixedAllSource
universe t k uc ul j

/-- Apply the ray criterion to the transport selected for each pair of rows.
The reverse and marked forward conditions stay on the same parameter space. -/
theorem AtKeys.ofMatrix (rays : MixedMatrixRaysStatement.{t,v,k,i,u,max (u+1) r,o,a,u,ul})
    (hK : ChartedKeyChangeStatement.{u,uc,ul,t,v,k,i,u,max (u+1) r,o,a,u})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (R : MixedOperators.RowContext.{u,uc,ul} F E)
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,u,max (u+1) r,o} K} (D : B.Transfers.{t,v,k,i,u,max (u+1) r,o,a})
    {L₀ : Type u} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    (T : B.GeometricOperators.{t,v,k,i,u,r,o,u} L₀) (marked : Prop)
    {nn : ℕ} {d : Fin nn → ℕ} (Z : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j))
    (a b : Key K)
    {hg : (B.P a).group = (B.P b).group}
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
    (O : D.OrderedCuts a 0) (e : O.rows.Relabel (D.packetRows a 0))
    [(B.group a).haar.Regular] (A : (B.group a).ComponentChoice)
    (τ : Equiv.Perm (N.rows E₀)) (c : rationalPoints T₀ ≃ₜ* rationalPoints T₀)
    (coh : S.Coherent) (cen : S.CentralMeasures) (tor : S.TorusMeasures)
    {Y : Type u} [TopologicalSpace Y] [ZeroDimensionalSpace Y]
    (params : (MixedSourceMatching.localData M coh cen tor).Parameters Y)
    (ht : IsConnectedReductive T₀) (labels : OperatorLabels T O e)
    (geom : ∀ P : RowPair.{u,uc,ul} R.σ R.square R.continuous R.ψ R.c Z D a b,
      let X := (hK R.continuous C P).choose
      ∃ cut : ∀ s, reflect s = s → CutLevi (X.Y.atSource X.groupIndex) s,
        MatrixRays (Z := O) (e := e) M C.C C.J cut)
    (sym : Symmetry M τ c) (align : ∀ z, C.J.e (c z) = act A (C.J.e z))
    (rev : MixedSourceMatching.Reverse.{u,j,u} params τ) (fwd : marked → params.Covered.{u,j,u})
    (hinv : marked → Function.Involutive (rationalPoints.mapEquiv α)) :
    AtKeys.{u,r,i,o,t,v,k,a,uc,ul,j} hK R D T marked Z a b := by
  refine .charts C O e A τ c coh cen tor params ht labels ?_ sym align rev fwd hinv
  intro P
  obtain ⟨cut,h⟩ := geom P
  exact ⟨cut, rays (Z := O) (e := e) M C.C C.J cut h⟩

end MixedImageFamily
end Langlands.Endoscopy.CoTempered
