import Langlands.Endoscopy.CoTempered.FlagFractions
import Langlands.Endoscopy.CoTempered.FlagCommon

/-! # Normalized reflection edges of the classical flag diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter _root_.Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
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
set_option genSizeOf false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]

namespace FlagSeries
attribute [local instance] affine
variable {b : ℕ+} {k : ℕ} (Z : FlagSeries.{u,v} G b k) (C : FlagCompact G)
  {e : Fin k → ℝ} {q : ℕ} {f : ℂ → ℂ}

/-- A determinant valuation with primitive total order on the moving
blocks. The order on each residual block is unrestricted. -/
structure MovingPoint where
  m : parabolicLeviPointSubgroup Z.p Z.l
  order : ∑ i, (Valuations.orders Z.r Z.δ m).toAdd (.inl i) = 1

def MovingPoint.fraction {Z : FlagSeries.{u,v} G b k} (x : Z.MovingPoint)
    (hq : LocalField.residueCardinality F = q) (a : SpectralFraction q f) :
    LineFraction (Z.series C) e f :=
  Z.fraction C (r := 1) ((show LocalField.residueCardinality F ^ 1 = q by rw [pow_one,hq]).symm ▸ a)
    Nat.zero_lt_one x.m (by simpa using x.order)

end FlagSeries

namespace FlagTorus.Frame.Rectangle
variable
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)
  (ψ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
  {d : ℕ} (τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
  (inv : rationalPoints G → InversionFields X.ψF)

attribute [local instance] Wing.affine
variable (W : Wing B e) (δ : rationalCharacters W.M)
  (σ : SmoothRep.{0,u,v} ℂ (rationalPoints W.M))
  (E : Wing.Edge W D hG δ σ C) (ha : σ.IsAdmissible) (hl : σ.HasFiniteLength)

local notation "Z₀" => (Wing.node W hG δ σ).series C
local notation "w₁" => Wing.lift W D hG δ σ C

local notation "L₀" => D.node hG π (FlagRanks.Pair.bottom labels e pos inj).source
local notation "M₀" => Wing.node W hG δ σ
local notation "e₀" => fun i : Fin 0 => (i.elim0 : ℝ)

/-- Replace just the scalar fraction on the refined bottom edge. -/
def withBase {f : ℂ → ℂ} (a : LineFraction ((L₀).series C) e f) :
    Rectangle.{u,v,w} D hG π C e pos inj :=
  { H with base := (L₀).scaleOfLine C a H.base.mass H.base.nonzero }

/-- The same compact mass for the maximal edge as for the refined one. -/
def withOuter {f : ℂ → ℂ} (a : LineFraction (Z₀) (e₀) f) : Wing.Edge W D hG δ σ C :=
  { E with data := { E.data with
      num := a.num, den := a.den, mass := H.base.mass, nonzero := H.base.nonzero,
      regular := ⟨Series.singleParameter a.regular.choose, a.regular.choose_spec⟩ } }

local notation "β" => X.refinedMultiplier ψ τ (inv D.g)
local notation "α" => X.maximalMultiplier ψ τ (inv D.g)

section
local notation "S₀" => Wing.single W D hG δ σ C E ha hl

/-- The two long images have a common value at the identity and the
maximal operator is regular in the compact charts. -/
structure ImageData where
  columns : H.diagram.upper.Columns e (Z₀) (w₁)
  same : ∀ v, columns.left.value v = columns.right.value v
  regular : (Z₀).singleLine.RegularMap ((Z₀).singleLine.translate (w₁)) (S₀).op

variable {H W δ σ E ha hl} in
def ImageData.images (Q : H.ImageData W δ σ E ha hl) : H.diagram.upper.Images e :=
  Q.columns.images (S₀)
end

section
local notation "H₁" => withBase (X := X) (f := β) H
local notation "E₁" => withOuter (X := X) (f := α) H W δ σ E

/-- Each scalar is built into its own edge. Nonvanishing on the line
for the refined fraction supplies the common chamber directly. -/
def compareFractions (a₁ : LineFraction ((L₀).series C) e β) (b₁ : LineFraction (Z₀) (e₀) α)
    (Q : ImageData (X := X) (H₁ a₁) W δ σ (E₁ b₁) ha hl)
    (R : Subring F) (hK : ∀ x, x ∈ C.K ↔
      integralEntries R (ρ.rationalMatrix x) ∧ integralEntries R (ρ.rationalMatrix x⁻¹)) :
    UpperSeries.Images.Comparison.{u,v,z,v,v} X (Q.images) := by
  have hc := ((H₁ a₁).bottom_line a₁.regular).common (Wing.single_line W D hG δ σ C (E₁ b₁) ha hl)
  refine (H₁ a₁).wingComparison (X := X) ψ τ inv W δ σ (E₁ b₁) ha hl Q.columns R hK rfl Q.same Q.regular hc.choose ?_
  filter_upwards [hc.choose_spec] with s hs
  exact fun _ _ => ⟨hs.1, a₁.value s, hs.2, b₁.value s⟩

end

variable (hq : LocalField.residueCardinality F = X.F.canonicalTopologicalData.residueCardinality)

/-- The refined Levi sees the Langlands parameter. -/
def langlandsFraction (x : (L₀).MovingPoint) : LineFraction ((L₀).series C) e β :=
  FlagSeries.MovingPoint.fraction (Z := L₀) (e := e) (f := β) C x hq
    (SpectralFraction.reflection ψ X.gl X.φπ₀ τ (inv D.g))

/-- The maximal Levi sees the associated Artin representation of the
residual Arthur parameter. -/
def arthurFraction (y : (M₀).MovingPoint) : LineFraction (Z₀) (e₀) α :=
  FlagSeries.MovingPoint.fraction (Z := M₀) (e := e₀) (f := α) C y hq
    (SpectralFraction.reflection ψ X.gl (associatedArtinRep X.ψ₀) τ (inv D.g))

local notation "L₁" => langlandsFraction (X := X) (D := D) (C := C) (π := π) (hG := hG)
  (e := e) (pos := pos) (inj := inj) ψ τ inv hq
local notation "A₁" => arthurFraction (X := X) (D := D) (C := C) (hG := hG)
  ψ τ inv W δ σ hq

/-- Construct the comparison from primitive determinant coordinates on
the two Levis. Both fractions use the same lift, pure grade, measure and
root fields. No fraction evaluation is an input. -/
def normalizedComparison (x : (L₀).MovingPoint) (y : (M₀).MovingPoint)
    (Q : ImageData (X := X) (withBase (X := X) H (L₁ x)) W δ σ
      (withOuter (X := X) H W δ σ E (A₁ y)) ha hl)
    (R : Subring F) (hK : ∀ g, g ∈ C.K ↔
      integralEntries R (ρ.rationalMatrix g) ∧ integralEntries R (ρ.rationalMatrix g⁻¹)) :
    UpperSeries.Images.Comparison.{u,v,z,v,v} X Q.images :=
  H.compareFractions (X := X) ψ τ inv W δ σ E ha hl (L₁ x) (A₁ y) Q R hK

end FlagTorus.Frame.Rectangle
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
