import Langlands.Endoscopy.CoTempered.FlagFactors
import Langlands.Endoscopy.CoTempered.FlagSummand
import Langlands.Endoscopy.CoTempered.FlagFixed

/-! # Continued reordering and the selected summand on one diagram -/

noncomputable section
open MeasureTheory Filter _root_.Topology
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.IntegralDiagram
open GenericIntertwining UpperSeries
universe g r u i o
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  (Y : IntegralDiagram.{g,max g r} b k K) (e : Fin k → ℝ)
local notation "m₀" => exponents b e 0
local notation "A'" => Y.P₂.translate Y.w₂

/-- Joint inputs from the two reordering integrals. The same left integral
is used for the square, open cell and comparison of composition factors. -/
structure ReorderingData where
  [ml : MeasurableSpace Y.reorder.change.w.domain]
  [bl : BorelSpace Y.reorder.change.w.domain]
  [mr : MeasurableSpace Y.reorder'.change.w.domain]
  [br : BorelSpace Y.reorder'.change.w.domain]
  par : Y.wP₁.D = Y.P₁.D
  rep : Y.reorder'.change.w.rep = Y.reorder.change.w.rep
  hχ : Y.P₂.FixedRay Y.w₂ (m₀)
  hl : LineChamber {z | Y.P₂.χ (radial (m₀) z) ∈ Y.reorder.Ω}
  hr : LineChamber {z | (A').χ (radial (m₀) z) ∈ Y.reorder'.Ω}
  vol : ∀ r l, HEq (Y.reorder'.J r).measure (Y.reorder.J l).measure
  sc : ∀ z (l : Y.P₂.χ (radial (m₀) z) ∈ Y.reorder.Ω)
      (r : (A').χ (radial (m₀) z) ∈ Y.reorder'.Ω),
    Y.reorder'.scalar ⟨_,r⟩ = Y.reorder.scalar ⟨_,l⟩
  unit : Y.reorder.UnitAt m₀
  hk : Y.reorder.change.w.rep ∈ K
  generic : Y.reorder.change.Comparison m₀
  finite : (Y.P₁.smooth m₀).HasFiniteLength

variable {Y e} (R : ReorderingData.{g,r} Y e) [T2Space G]
  (J : Y.upper.Images e)

include R in
theorem ReorderingData.square (P : Y.upper.Presentations e)
    (φ : (Y.w₂.act ((Y.P₂.onLine e).family 0)).Equiv ((Y.P₂.onLine e).family 0))
    (one : ∀ f x, (J.atOne f).1.1 x = Y.middleValue e φ (f.1.1 x)) :
    ∀ f, J.atOne (J.diagram.right.reorder 0 f) =
      J.diagram.left.reorder 0 (J.diagram.P₂.identify J.diagram.w₂ φ f) := by
  let := R.ml
  let := R.bl
  let := R.mr
  let := R.br
  exact Series.IntegralData.continue_square (m := m₀) Y.reorder Y.reorder'
    ((Y.P₂.onLine e).identify Y.w₂ φ).toLinearEquiv.toLinearMap J.atOne.toLinearEquiv.toLinearMap
    R.par R.rep (fun p v => (Y.reorder.change.fixed p v).trans (Y.reorder.change.fixed m₀ v).symm)
    (fun p v => (Y.reorder'.change.fixed p v).trans (Y.reorder'.change.fixed m₀ v).symm)
    R.hχ R.hl R.hr R.vol R.sc P.entire P.nonzero P.five.1 P.five.2.2.2.1 φ (fun _ _ => rfl) one
end

variable {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G]
  [SecondCountableTopology X.G] {A : SortedModel X} {Q : Parabolic X.G}
  {C : A.Refined Q} {U : OpenSubgroup X.G} {b : ℕ+} {k : ℕ}
  {Y : IntegralDiagram.{g,max g r} b k U} {e : Fin k → ℝ}
  (R : ReorderingData.{g,r} Y e) (Z : SortedModel.Refined.Charts C (Y.P₂.onLine e) Y.w₂)
  (J : Y.upper.Images e) (T : A.Decomposition)
  (paired : X.I.act.IntertwiningMap X.I.act) (img : X.I.act.Equiv (J.I.induced 0).act)
local notation "m₀" => exponents b e 0
local notation "col" => C.column J.diagram Z.fine img
local notation "maps₀" => T.maps (col) paired

include R in
theorem ReorderingData.selected (P : Y.upper.Presentations e) (B : Subgroup X.G)
    (flags : ReorderingFlags.{u,g} Y.reorder.change.w Q.P B)
    (jac : (maps₀).JacquetData Q B) : (maps₀).SelectedImageInputs (col) := by
  let := R.ml
  let := R.bl
  refine Y.selected_inputs e Z J T paired img B flags ?_ R.hk
    (fun p v => (Y.reorder.change.fixed p v).trans (Y.reorder.change.fixed m₀ v).symm)
    P R.unit jac ?_
  · let t : Y.reorder'.Ω := ⟨_,Y.reorder'.chamber.self_of_nhds⟩
    exact fun z z' => eq_of_heq ((R.vol t z).symm.trans (R.vol t z'))
  · exact factors.{g,r} Y e P R.generic
      (T := SmoothRep.of A.P₂.act (Induction.smoothInduced_smooth _ _))
      (C.source.trans Z.fine.symm) R.finite

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.IntegralDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open BlockOrders

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,max u v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,max u v,w} D hG π C e pos inj)

local notation "Q₂" => FlagRanks.Pair.sorted labels e pos inj
local notation "m₀" => exponents X.b e 0
local notation "P₂" => (D.node hG π (Q₂).source).series C

attribute [local instance] Series.IntegralData.quotientSpace

/-- Read the joint data from rational flags, the one regular scale at the
mark and the same-Levi Plancherel family. -/
def reorderingData (full : B.FullAxes) (S : H.ReorderScales (X := X))
    (hn : H.reorder.num.val ((P₂).χ m₀) ≠ 0) (hd : H.reorder.den.val ((P₂).χ m₀) ≠ 0)
    (J : H.diagram.reorder.change.Comparison m₀) :
    IntegralDiagram.ReorderingData.{u,v} H.diagram e where
  ml := borel _
  bl := ⟨rfl⟩
  mr := borel _
  br := ⟨rfl⟩
  par := rfl
  rep := H.right_rep
  hχ := H.fixedRay full
  hl := H.leftRay S.left
  hr := H.rightRay S.right
  vol := H.reorderMeasures S.mass
  sc := S.scalar
  unit := H.diagram.reorder.unitAt_of_ratio H.reorder.num H.reorder.den hn hd
    (fun z => z.property.2) H.left_scalar
  hk := show (1 : rationalPoints G) ∈ C.K from C.K.one_mem
  generic := J
  finite := middle_finite.{u,v,w} H (m₀)

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
