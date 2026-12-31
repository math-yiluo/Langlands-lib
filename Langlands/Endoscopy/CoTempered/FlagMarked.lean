import Langlands.Endoscopy.CoTempered.FlagMoving
import Langlands.Endoscopy.CoTempered.FlagNaturality

/-! # The two squares of the rational tensor realization by continuation -/

noncomputable section
open MeasureTheory Filter _root_.Topology
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.IntegralDiagram
open GenericIntertwining UpperSeries
open scoped TensorProduct
universe g r v t a l
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
  {K : OpenSubgroup G} {b : ℕ+} {k : ℕ} (Y : IntegralDiagram.{g,r} b k K) (e : Fin k → ℝ)
  {Z : Series.{g,r,0} (Parameters 1 0) K} {w : Lift Z.D Z.D}
  (L : Y.upper.Columns e Z w)
  (φ : (Y.w₂.act ((Y.P₂.onLine e).family 0)).Equiv ((Y.P₂.onLine e).family 0))
  (E : (w.act (Z.singleLine.family 0)).Equiv (Z.singleLine.family 0))
  (S : ∀ s, (Z.singleLine.induced s).act.IntertwiningMap ((Z.singleLine.translate w).induced s).act)

local notation "p₀" => exponents b e 0
local notation "A'" => Y.P₂.translate Y.w₂

/-- Regularity of the two reorderings, independent of the choice of the
refined fraction on the bottom arrow. -/
def ReorderRegular : Prop :=
  ∃ d, AnalyticOnNhd ℂ d Set.univ ∧ d (p₀) ≠ 0 ∧
    Cleared Y.P₂.frame Y.P₁.frame Y.reorder.arrow d ∧
    Cleared (A').frame Y.wP₁.frame Y.reorder'.arrow d

omit [T2Space G] [SecondCountableTopology G] in
theorem reorder_regular (P : Y.upper.Presentations e) : Y.ReorderRegular e :=
  ⟨P.common, P.entire, P.nonzero, P.five.1, P.five.2.2.2.1⟩

variable {V : Type v} [AddCommGroup V] [Module ℂ V] {T : Type t} [AddCommGroup T] [Module ℂ T]
  {X : Type a} [AddCommGroup X] [Module ℂ X] {W : Type l} [AddCommGroup W] [Module ℂ W]
  {q : V →ₗ[ℂ] X} {p : T →ₗ[ℂ] W} {ev : Z.singleLine.A ≃ₗ[ℂ] X ⊗[ℂ] W}
  {H : Inside (Y.P₁.onLine e) Z.singleLine} {H' : Inside (Y.wP₁.onLine e) (Z.singleLine.translate w)}
  (C : TensorQuotient H q p ev) (B : TensorQuotient H' q p ev) (U : V ≃ₗ[ℂ] V)
  (hg : ∀ m u, U (B.gl 0 m u) = C.gl 0 m (U u))
  (hs : ∀ m z, B.residual 0 m z = C.residual 0 m z)

/-- Continue the first square from the two open chambers on the ray and
verify the second on tensor coordinates at the mark. -/
theorem tensor_continued [MeasurableSpace Y.reorder.change.w.domain]
    [BorelSpace Y.reorder.change.w.domain] [MeasurableSpace Y.reorder'.change.w.domain]
    [BorelSpace Y.reorder'.change.w.domain]
    (par : Y.wP₁.D = Y.P₁.D) (rep : Y.reorder'.change.w.rep = Y.reorder.change.w.rep)
    (hlv : ∀ p (v : Y.P₂.A), Y.reorder.change.identify p v = Y.reorder.change.identify (p₀) v)
    (hrv : ∀ p (v : (A').A), Y.reorder'.change.identify p v = Y.reorder'.change.identify (p₀) v)
    (hχ : Y.P₂.FixedRay Y.w₂ (p₀)) (reg : Y.ReorderRegular e)
    (hl : LineChamber {z | Y.P₂.χ (radial (p₀) z) ∈ Y.reorder.Ω})
    (hr : LineChamber {z | (A').χ (radial (p₀) z) ∈ Y.reorder'.Ω})
    (vol : ∀ r l, HEq (Y.reorder'.J r).measure (Y.reorder.J l).measure)
    (sc : ∀ z (l : Y.P₂.χ (radial (p₀) z) ∈ Y.reorder.Ω)
        (r : (A').χ (radial (p₀) z) ∈ Y.reorder'.Ω),
      Y.reorder'.scalar ⟨_,r⟩ = Y.reorder.scalar ⟨_,l⟩)
    (left : L.left.quotient 0 = C.quotient 0) (right : L.right.quotient 0 = B.quotient 0)
    (one : L.atOne = C.middle B U hg hs)
    (pure : ∀ u t, C.evaluate (U u ⊗ₜ[ℂ] t) = Y.middleValue e φ (B.evaluate (u ⊗ₜ[ℂ] t)))
    (chart : ∀ u t, E (ev.symm (q u ⊗ₜ[ℂ] p t)) = ev.symm (q (U u) ⊗ₜ[ℂ] p t)) :
    (Y.markedIdent e L φ E S).Natural := by
  constructor
  · obtain ⟨d,hd,hm,hL,hR⟩ := reg
    refine Series.IntegralData.continue_square (m := p₀) Y.reorder Y.reorder'
      ((Y.P₂.onLine e).identify Y.w₂ φ).toLinearEquiv.toLinearMap L.atOne.toLinearEquiv.toLinearMap
      par rep hlv hrv hχ hl hr vol sc hd hm hL hR φ (fun _ _ => rfl) ?_
    rw [one]
    exact C.middle_value B U hg hs (Y.middleValue e φ) pure
  · change ∀ f, Z.singleLine.identify w E (L.right.quotient 0 f) = L.left.quotient 0 (L.atOne f)
    rw [left,right,one]
    exact C.quotient_square B U hg hs E chart

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.IntegralDiagram

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series.IntegralData
open GenericIntertwining Plancherel Mixed
universe g r
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K} {T : A.NormChart}

theorem sourceChart_mem (h : T = A.normChart) (I : (A.withChart T).IntegralData B)
    (p : Parameters b k) (hp : A.χ p ∈ (I.sourceChart h).Ω) : T.χ p ∈ I.Ω := by
  subst T
  exact hp

end Langlands.Endoscopy.CoTempered.MainDiagram.Series.IntegralData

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
set_option maxHeartbeats 6600000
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
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

local notation "Q₂" => FlagRanks.Pair.sorted labels e pos inj
local notation "m₀" => exponents X.b e 0
local notation "P₂" => (D.node hG π (Q₂).source).series C
local notation "P₂'" => (D.other hG π C (Q₂).source).series C

/-- Conditions on the two explicit scale fractions before passing to
operator continuation. -/
structure ReorderScales : Prop where
  mass : H.reorder'.mass = H.reorder.mass
  left : ∃ z, H.reorder.den.val ((P₂).χ (radial m₀ z)) ≠ 0
  right : ∃ z, H.reorder'.den.val ((P₂').χ (radial m₀ z)) ≠ 0
  cross : ∀ z, H.reorder'.num.val ((P₂').χ (radial m₀ z)) * H.reorder.den.val ((P₂).χ (radial m₀ z)) =
    H.reorder.num.val ((P₂).χ (radial m₀ z)) * H.reorder'.den.val ((P₂').χ (radial m₀ z))

open Reversal
local notation "W₂" => D.reflect hG π (Q₂).source

theorem rightDen (p : Parameters X.b k)
    (hp : (H.diagram.P₂.translate H.diagram.w₂).χ p ∈ H.diagram.reorder'.Ω) :
    H.reorder'.den.val ((P₂').χ p) ≠ 0 := by
  have ha := ((W₂).move C).admissible (B.admissible hG (Q₂).source D.δ π H.admissible)
  have hl := ((W₂).move C).finiteLength (B.finiteLength hG (Q₂).source D.δ π H.length)
  have step : DiagramStep (relabel labels) e (BlockOrders.sorted (exponent labels e) (wings labels))
      (BlockOrders.middle (exponent labels e) (wings labels)) := by
    left
    have h := RegularStep.right (x := exponent (relabel labels) e) (a := wings (relabel labels))
    simpa only [exponent_eq, wings_eq, neg_neg] using h
  have hm := Series.IntegralData.sourceChart_mem ((W₂).chart_eq C)
    ((Frame.right C H.sorted H.middle H.reorder').integral e step ha hl) p hp
  exact hm.2

theorem ReorderScales.scalar {H : Rectangle.{u,v,w} D hG π C e pos inj}
    (A : H.ReorderScales (X := X)) (z : ℂ)
    (l : H.diagram.P₂.χ (radial m₀ z) ∈ H.diagram.reorder.Ω)
    (r : (H.diagram.P₂.translate H.diagram.w₂).χ (radial m₀ z) ∈ H.diagram.reorder'.Ω) :
    H.diagram.reorder'.scalar ⟨_,r⟩ = H.diagram.reorder.scalar ⟨_,l⟩ := by
  have hl : H.reorder.den.val ((P₂).χ (radial m₀ z)) ≠ 0 := l.2
  exact (H.right_scalar _ r).trans (((div_eq_div_iff (H.rightDen _ r) hl).mpr (A.cross z)).trans
    (H.left_scalar ⟨_,l⟩).symm)

attribute [local instance] Wing.affine
variable (W : Wing B e) (δ : rationalCharacters W.M)
  (σ : SmoothRep.{0,u,v} ℂ (rationalPoints W.M))

local notation "Z₀" => (Wing.node W hG δ σ).series C
local notation "w₁" => Wing.lift W D hG δ σ C
local notation "I₀" => (Z₀).singleLine
attribute [local instance] measurableQuotient borelQuotient
open UpperSeries
open scoped TensorProduct
universe r t m n
set_option genSizeOf false
variable {V : Type r} [AddCommGroup V] [Module ℂ V] {T : Type t} [AddCommGroup T] [Module ℂ T]
  {A₁ : Type m} [AddCommGroup A₁] [Module ℂ A₁] {A₂ : Type n} [AddCommGroup A₂] [Module ℂ A₂]

local notation "Y" => H.diagram.upper
local notation "N₁" => H.middleFlags (X := X) W δ σ
local notation "p₁" => exponents X.b e

variable {q : V →ₗ[ℂ] A₁} {p : T →ₗ[ℂ] A₂} {ev : σ ≃ₗ[ℂ] A₁ ⊗[ℂ] A₂} {U : V ≃ₗ[ℂ] V}

namespace TensorData
variable {H W δ σ} (Q : H.TensorData (X := X) W δ σ q p ev U)
local notation "A₂₀" => (H.diagram.P₂.onLine e)
local notation "p₀" => exponents X.b e 0
local notation "L" => H.diagram.reorder
local notation "R" => H.diagram.reorder'

set_option maxHeartbeats 650000
/-- Both naturality squares on the rational flags with the chosen tensor
maps. The marked point need not be an initial integral parameter. -/
theorem continued
    (φ : (H.diagram.w₂.act ((A₂₀).family 0)).Equiv ((A₂₀).family 0))
    (E : IntegralDiagram.outerIdentification (Z₀) (w₁))
    (hχ : H.diagram.P₂.FixedRay H.diagram.w₂ (p₀)) (reg : H.diagram.ReorderRegular e)
    (A : H.ReorderScales (X := X))
    (pure : ∀ u t, Q.left.evaluate (U u ⊗ₜ[ℂ] t) =
      H.diagram.middleValue e φ (Q.right.evaluate (u ⊗ₜ[ℂ] t)))
    (chart : ∀ u t, E (ev.symm (q u ⊗ₜ[ℂ] p t)) = ev.symm (q (U u) ⊗ₜ[ℂ] p t))
    (S : IntegralDiagram.outerOperator (Z₀) (w₁)) :
    (H.diagram.markedIdent (Z := Z₀) (w := w₁) e Q.columns φ E S).Natural := by
  refine H.diagram.tensor_continued (Z := Z₀) (w := w₁) (H := (N₁).1) (H' := (N₁).2)
    (q := q) (p := p) (ev := ev) e Q.columns φ E S Q.left Q.right U Q.gl Q.residual
    rfl H.right_rep (fun _ _ => rfl) ?_ hχ reg (H.leftRay A.left) (H.rightRay A.right)
    (H.reorderMeasures A.mass) A.scalar ?_ ?_ ?_ pure chart
  · intro x v
    exact (H.right_apply x v).trans (H.right_apply (p₀) v).symm
  · exact Q.left.quotient_eq _ (Q.first_slice 0)
  · exact Q.right.quotient_eq _ (Q.second_slice 0)
  · exact Q.left.middle_eq Q.right U Q.gl Q.residual _ Q.middle_slice

end TensorData
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
