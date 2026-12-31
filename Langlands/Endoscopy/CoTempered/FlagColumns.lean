import Langlands.Endoscopy.CoTempered.FlagTensor
import Langlands.Endoscopy.CoTempered.FlagSpecialized

/-! # Common projections and the two long images of the rational rectangle -/

noncomputable section
open MeasureTheory Filter _root_.Topology
open scoped NNReal ENNReal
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
  (ψ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
  {d : ℕ} (τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
  (inv : rationalPoints G → InversionFields X.ψF)

attribute [local instance] Wing.affine
variable (W : Wing B e) (δ : rationalCharacters W.M)
  (σ : SmoothRep.{0,u,v} ℂ (rationalPoints W.M))
  (E : Wing.Edge W D hG δ σ C) (ha : σ.IsAdmissible) (hl : σ.HasFiniteLength)

local notation "Z₀" => (Wing.node W hG δ σ).series C
local notation "w₁" => Wing.lift W D hG δ σ C
open ReflectionAdjoint LiteralInverse
universe x y i j

local notation "I₀" => (Z₀).singleLine
local notation "L₀" => D.node hG π (FlagRanks.Pair.bottom labels e pos inj).source

attribute [local instance] measurableQuotient borelQuotient
local notation "μ₁" => H.outerHaar W δ σ
local notation "H₁" => H.withBase (X := X)
local notation "F₁" => LineFraction ((L₀).series C) e (X.refinedMultiplier ψ τ (inv D.g))
local notation "T₁" => H.outerPair (X := X) ψ τ inv W δ σ ha
open UpperSeries
open scoped TensorProduct
universe r t m n
set_option genSizeOf false
variable {V : Type r} [AddCommGroup V] [Module ℂ V] {T : Type t} [AddCommGroup T] [Module ℂ T]
  {A₁ : Type m} [AddCommGroup A₁] [Module ℂ A₁] {A₂ : Type n} [AddCommGroup A₂] [Module ℂ A₂]

local notation "Y" => H.diagram.upper
local notation "N₁" => H.middleFlags (X := X) W δ σ
local notation "p₁" => exponents X.b e

/-- Two sets of inner coordinates for one pair of tensor projections.
The evaluation map has the common refined inducing space as target. -/
structure TensorData (q : V →ₗ[ℂ] A₁) (p : T →ₗ[ℂ] A₂)
    (ev : σ ≃ₗ[ℂ] A₁ ⊗[ℂ] A₂) (U : V ≃ₗ[ℂ] V) where
  gl_onto : Function.Surjective q
  residual_onto : Function.Surjective p
  left : TensorQuotient (N₁).1 q p ev
  right : TensorQuotient (N₁).2 q p ev
  gl : ∀ m v, U (right.gl 0 m v) = left.gl 0 m (U v)
  residual : ∀ m t, right.residual 0 m t = left.residual 0 m t
  value : σ →ₗ[ℂ] π
  detects : Detects (I₀) value
  first : left.PureTest (P₀ := (Y).P₀.onLine e) (fun s => (Y).long (p₁ s)) value
  second : right.PureTest (P₀ := (Y).wP₀.onLine e) (fun s => (Y).long' (p₁ s)) value

variable {q : V →ₗ[ℂ] A₁} {p : T →ₗ[ℂ] A₂} {ev : σ ≃ₗ[ℂ] A₁ ⊗[ℂ] A₂} {U : V ≃ₗ[ℂ] V}

namespace TensorData
variable {H W δ σ} (Q : H.TensorData (X := X) W δ σ q p ev U)

/-- The image maps and the middle isomorphism use the canonical middle
refinements of the frame. -/
def columns : (Y).Columns e (Z₀) (w₁) where
  left := Q.left.image (P₀ := (Y).P₀.onLine e) _ Q.value Q.gl_onto Q.residual_onto Q.detects Q.first
  right := Q.right.image (P₀ := (Y).wP₀.onLine e) _ Q.value Q.gl_onto Q.residual_onto
    (Q.detects.translate (w₁)) Q.second
  atOne := Q.left.middle Q.right U Q.gl Q.residual

theorem common (v : σ) : Q.columns.left.value v = Q.columns.right.value v := rfl

theorem first_slice (s : ℂ) (f : (((Y).P₁.onLine e).induced s).Sec) (x : rationalPoints G) :
    ev ((Q.columns.left.quotient s f).1.1 x) = TensorProduct.map q p (Q.left.slice s x f) :=
  Q.left.quotient_apply s f x

theorem second_slice (s : ℂ) (f : (((Y).wP₁.onLine e).induced s).Sec) (x : rationalPoints G) :
    ev ((Q.columns.right.quotient s f).1.1 x) = TensorProduct.map q p (Q.right.slice s x f) :=
  Q.right.quotient_apply s f x

theorem middle_slice (f : (((Y).wP₁.onLine e).induced 0).Sec) (x : rationalPoints G) :
    Q.left.slice 0 x (Q.columns.atOne f) =
      TensorProduct.map U.toLinearMap (LinearMap.id : T →ₗ[ℂ] T) (Q.right.slice 0 x f) := by
  have h := TensorQuotient.middle_apply (I := I₀) (w := w₁) (P := (Y).P₁.onLine e)
    (P' := (Y).wP₁.onLine e) (H := (N₁).1) (H' := (N₁).2)
    (e := ev) (q := q) (p := p) Q.left Q.right U Q.gl Q.residual f x
  simpa only [columns] using h

end TensorData

/-- The refined multiplier does not change either long image. -/
def rebase (a₁ : F₁) (Q : H.TensorData (X := X) W δ σ q p ev U) :
    (H₁ a₁).diagram.upper.Columns e (Z₀) (w₁) :=
  ⟨Q.columns.left, Q.columns.right, Q.columns.atOne⟩

include E hl in
theorem tensorAtZero (a₁ : F₁)
    (P : ReflectionInput.{z,u,v,x,y,i,j} (I₀) (w₁) (μ₁) ψ τ inv)
    (Q : H.TensorData (X := X) W δ σ q p ev U)
    (R : Subring F) (hK : ∀ x, x ∈ C.K ↔
      integralEntries R (ρ.rationalMatrix x) ∧ integralEntries R (ρ.rationalMatrix x⁻¹))
    (ch : (H₁ a₁).diagram.Chambers) (pres : (H₁ a₁).diagram.upper.Presentations e)
    (prod : (H₁ a₁).LocalProducts ch) (dual : X.ResidualDual) :
    let J := (H.rebase (X := X) ψ τ inv W δ σ a₁ Q).regularImages (T₁ P).direct
    let D₀ := J.diagram.compact
    let Z := D₀.fiber 0
    Function.Bijective Z.maximal ∧
      ∀ ident : Z.Identification, ident.Natural →
        (∃ f, Z.left.vertical (ident.top f) ≠ 0) →
        Commutes ident.top ident.paired Z.left.vertical X.ratio ∧
          ∃ c, ExtendsAtZero X.ratio c ∧ c ≠ 0 ∧ D₀.charts.OnImage J.bottom c ∧
            ∀ f, Z.right.vertical (Z.sorted f) = c⁻¹ • Z.maximal (Z.left.vertical f) :=
  H.specializedAtZero (X := X) ψ τ inv W δ σ E ha hl a₁ P
    (H.rebase (X := X) ψ τ inv W δ σ a₁ Q) Q.common R hK ch pres prod dual

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
