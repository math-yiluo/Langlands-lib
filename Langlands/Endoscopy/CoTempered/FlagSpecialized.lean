import Langlands.Endoscopy.CoTempered.FlagPair
import Langlands.Endoscopy.CoTempered.FlagRegular

/-! # Specialization of the flag rectangle with a regular maximal reflection -/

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
local notation "μ₀" => radicalHaar (I₀).D.N (I₀).D.closed D.g C.K C.compact H.base.mass H.base.nonzero

local instance measurableQuotient (U V : Subgroup (rationalPoints G)) (g : rationalPoints G) :
    MeasurableSpace (WeylQuotient U V g) := borel _
local instance borelQuotient (U V : Subgroup (rationalPoints G)) (g : rationalPoints G) :
    BorelSpace (WeylQuotient U V g) := ⟨rfl⟩

/-- Use the conjugated compact orbit in the maximal radical to realize
exactly the mass of the refined bottom integral. -/
def outerHaar : Measure (I₀).D.N := (μ₀).choose

local notation "μ₁" => H.outerHaar W δ σ

/-- The measure on the outer edge is fixed by the bottom edge, while
its auxiliary fraction is only used to obtain raw integrals. -/
def outerEdge : Wing.Edge W D hG δ σ C :=
  { E with data := { E.data with mass := H.base.mass, nonzero := H.base.nonzero } }

local notation "E₁" => H.outerEdge W δ σ E
local notation "S₁" => Wing.single W D hG δ σ C (E₁) ha hl

/-- Apply maximal regularity to the actual outer series. -/
def outerPair (P : ReflectionInput.{z,u,v,x,y,i,j} (I₀) (w₁) (μ₁) ψ τ inv) :
    RegularPair (I₀) (w₁) (μ₁) (X.maximalMultiplier ψ τ (inv D.g))
      (fun s => (reverseCorrection ψ (outerBlock X τ) P.other (inv D.g) (inv D.g⁻¹) : ℂ) *
        P.other.multiplier ψ (inv D.g⁻¹) (-s)) P.ν P.β := by
  have : (μ₁).IsHaarMeasure := (μ₀).choose_spec.1
  exact ReflectionInput.specialize (I₀) (w₁) (μ₁) ψ τ inv P
    (Wing.direction W hG δ σ C) (Wing.node_admissible W hG δ σ ha)

local notation "H₁" => H.withBase (X := X)
local notation "F₁" => LineFraction ((L₀).series C) e (X.refinedMultiplier ψ τ (inv D.g))
local notation "T₁" => H.outerPair (X := X) ψ τ inv W δ σ ha

/-- Compare the actual regular operator with the refined integral in
a common half-plane. Only the refined edge needs a scalar fraction. -/
def specializedComparison (a₁ : F₁)
    (P : ReflectionInput.{z,u,v,x,y,i,j} (I₀) (w₁) (μ₁) ψ τ inv)
    (L : (H₁ a₁).diagram.upper.Columns e (Z₀) (w₁))
    (same : ∀ v, L.left.value v = L.right.value v)
    (R : Subring F) (hK : ∀ x, x ∈ C.K ↔
      integralEntries R (ρ.rationalMatrix x) ∧ integralEntries R (ρ.rationalMatrix x⁻¹)) :
    UpperSeries.Images.Comparison.{u,v,z,v,v} X (L.regularImages (T₁ P).direct) := by
  have : (μ₁).IsHaarMeasure := (μ₀).choose_spec.1
  exact (H₁ a₁).regularComparison L (S₁) ψ τ inv (μ₁)
    (Wing.flag W hG δ σ C) (Wing.levi_eq W hG δ σ C) (Wing.radical W hG δ σ C) rfl R hK
    rfl same (T₁ P).direct (μ₀).choose_spec.2 (T₁ P).c (T₁ P).regular
    (Wing.single_line W D hG δ σ C (E₁) ha hl) ((H₁ a₁).bottom_line a₁.regular) a₁.value

include E hl in
/-- The paired equation uses the value of the Arthur-over-Langlands
quotient. Its inverse relates the two maps into the long image. -/
theorem specializedAtZero (a₁ : F₁)
    (P : ReflectionInput.{z,u,v,x,y,i,j} (I₀) (w₁) (μ₁) ψ τ inv)
    (L : (H₁ a₁).diagram.upper.Columns e (Z₀) (w₁))
    (same : ∀ v, L.left.value v = L.right.value v)
    (R : Subring F) (hK : ∀ x, x ∈ C.K ↔
      integralEntries R (ρ.rationalMatrix x) ∧ integralEntries R (ρ.rationalMatrix x⁻¹))
    (ch : (H₁ a₁).diagram.Chambers) (pres : (H₁ a₁).diagram.upper.Presentations e)
    (prod : (H₁ a₁).LocalProducts ch) (dual : X.ResidualDual) :
    let J := L.regularImages (T₁ P).direct
    let T := J.diagram.compact
    let Z := T.fiber 0
    Function.Bijective Z.maximal ∧
      ∀ ident : Z.Identification, ident.Natural →
        (∃ f, Z.left.vertical (ident.top f) ≠ 0) →
        Commutes ident.top ident.paired Z.left.vertical X.ratio ∧
          ∃ c, ExtendsAtZero X.ratio c ∧ c ≠ 0 ∧ T.charts.OnImage J.bottom c ∧
            ∀ f, Z.right.vertical (Z.sorted f) = c⁻¹ • Z.maximal (Z.left.vertical f) := by
  have hc := H.specializedComparison (X := X) ψ τ inv W δ σ E ha hl a₁ P L same R hK
  have hb := (T₁ P).pair.1
  exact ⟨hb, (H₁ a₁).atZero ch hc pres prod hb.1 dual⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
