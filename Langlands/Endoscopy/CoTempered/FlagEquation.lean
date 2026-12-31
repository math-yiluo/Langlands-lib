import Langlands.Endoscopy.CoTempered.FlagMarked

/-! # The unit in the rational tensor diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.WeylDiagram
open GenericIntertwining Langlands.Endoscopy.LocalFactor
universe g r
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (D : WeylDiagram.{g,r} K)
local notation "Z" => D.compact.fiber 0

/-- Joint conclusions for the paired map and the unpaired bottom arrow. -/
def UnitEquation (B : ∀ s, (D.compact.fiber s).Bottom) (ratio : ℂ → ℂ)
    (a : (Z).Identification) : Prop :=
  a.Natural ∧ Function.Bijective (Z).maximal ∧ Function.Bijective a.paired ∧
    ((∃ f, (Z).left.vertical (a.top f) ≠ 0) →
      ∃! c, ExtendsAtZero ratio c ∧ c ≠ 0 ∧ D.compact.charts.OnImage B c ∧
        (∀ f, a.paired ((Z).left.vertical f) = c • (Z).left.vertical (a.top f)) ∧
        ∀ f, (Z).right.vertical ((Z).sorted f) = c⁻¹ • (Z).maximal ((Z).left.vertical f))

/-- Compare the two scalar witnesses via the germ of the ratio, and
include invertibility after applying the maximal identification. -/
theorem uniqueUnit (B : ∀ s, (D.compact.fiber s).Bottom) (ratio : ℂ → ℂ)
    (a : (Z).Identification) (bij : Function.Bijective (Z).maximal)
    (diagram : Commutes a.top a.paired (Z).left.vertical ratio)
    (bottom : ∃ c, ExtendsAtZero ratio c ∧ c ≠ 0 ∧ D.compact.charts.OnImage B c ∧
      ∀ f, (Z).right.vertical ((Z).sorted f) = c⁻¹ • (Z).maximal ((Z).left.vertical f)) :
    Function.Bijective a.paired ∧
      ∃! c, ExtendsAtZero ratio c ∧ c ≠ 0 ∧ D.compact.charts.OnImage B c ∧
        (∀ f, a.paired ((Z).left.vertical f) = c • (Z).left.vertical (a.top f)) ∧
        ∀ f, (Z).right.vertical ((Z).sorted f) = c⁻¹ • (Z).maximal ((Z).left.vertical f) := by
  obtain ⟨c,hc,hn,ho,hb⟩ := bottom
  obtain ⟨d,hd,_,he⟩ := diagram
  have h : d = c := ExtendsAtZero.unique hd hc
  subst d
  exact ⟨a.atMaximal.toLinearEquiv.bijective.comp bij, c, ⟨hc,hn,ho,he,hb⟩,
    fun _ ht => ExtendsAtZero.unique ht.1 hc⟩

theorem unitEquation_of (B : ∀ s, (D.compact.fiber s).Bottom) (ratio : ℂ → ℂ)
    (a : (Z).Identification) (hn : a.Natural)
    (h : Function.Bijective (Z).maximal ∧
      ∀ e : (Z).Identification, e.Natural →
        (∃ f, (Z).left.vertical (e.top f) ≠ 0) →
        Commutes e.top e.paired (Z).left.vertical ratio ∧
          ∃ c, ExtendsAtZero ratio c ∧ c ≠ 0 ∧ D.compact.charts.OnImage B c ∧
            ∀ f, (Z).right.vertical ((Z).sorted f) = c⁻¹ • (Z).maximal ((Z).left.vertical f)) :
    D.UnitEquation B ratio a := by
  refine ⟨hn,h.1,a.atMaximal.toLinearEquiv.bijective.comp h.1,fun nz => ?_⟩
  have hc := h.2 a hn nz
  exact (D.uniqueUnit B ratio a h.1 hc.1 hc.2).2

end Langlands.Endoscopy.CoTempered.MainDiagram.WeylDiagram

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
variable {q : V →ₗ[ℂ] A₁} {p : T →ₗ[ℂ] A₂} {ev : σ ≃ₗ[ℂ] A₁ ⊗[ℂ] A₂} {U : V ≃ₗ[ℂ] V}

local notation "A₂₀" => (H.diagram.P₂.onLine e)
local notation "p₀" => exponents X.b e 0

/-- The regular direct family written on the two series of sections. -/
def onSections
    (P : ReflectionInput.{z,u,v,x,y,i,j} (I₀) (w₁) (μ₁) ψ τ inv) :
    IntegralDiagram.outerOperator (Z₀) (w₁) :=
  (T₁ P).direct

local notation "S₂" => H.onSections (X := X) ψ τ inv W δ σ ha

theorem onSections_bijective
    (P : ReflectionInput.{z,u,v,x,y,i,j} (I₀) (w₁) (μ₁) ψ τ inv) :
    Function.Bijective ((S₂ P) 0) := (T₁ P).pair.1

/-- The two long factorizations and the specialized maximal family on the same rectangle. -/
abbrev tensorImages
    (P : ReflectionInput.{z,u,v,x,y,i,j} (I₀) (w₁) (μ₁) ψ τ inv)
    (Q : H.TensorData (X := X) W δ σ q p ev U) :=
  Q.columns.regularImages (S₂ P)

local notation "E₁" => H.outerEdge W δ σ E
local notation "S₁" => Wing.single W D hG δ σ C (E₁) ha hl
local notation "μ₀" => radicalHaar (I₀).D.N (I₀).D.closed D.g C.K C.compact H.base.mass H.base.nonzero

/-- Conditions only on the refined scalar along the given exponent line. -/
structure RefinedScale : Prop where
  regular : ∃ s, H.base.den.val (H.diagram.P₀.χ (exponents X.b e s)) ≠ 0
  value : ∀ s, let z := H.diagram.P₀.χ (exponents X.b e s)
    H.base.num.val z / H.base.den.val z = X.refinedMultiplier ψ τ (inv D.g) s

theorem withBase_refined (a₁ : F₁) : (H₁ a₁).RefinedScale (X := X) ψ τ inv :=
  ⟨a₁.regular,a₁.value⟩

def tensorComparison (a₁ : H.RefinedScale (X := X) ψ τ inv)
    (P : ReflectionInput.{z,u,v,x,y,i,j} (I₀) (w₁) (μ₁) ψ τ inv)
    (Q : H.TensorData (X := X) W δ σ q p ev U)
    (R : Subring F) (hK : ∀ x, x ∈ C.K ↔
      integralEntries R (ρ.rationalMatrix x) ∧ integralEntries R (ρ.rationalMatrix x⁻¹)) :
    UpperSeries.Images.Comparison.{u,v,z,v,v} X (H.tensorImages (X := X) ψ τ inv W δ σ ha P Q) := by
  have : (μ₁).IsHaarMeasure := (μ₀).choose_spec.1
  exact H.regularComparison Q.columns (S₁) ψ τ inv (μ₁)
    (Wing.flag W hG δ σ C) (Wing.levi_eq W hG δ σ C) (Wing.radical W hG δ σ C) rfl R hK
    rfl Q.common (T₁ P).direct (μ₀).choose_spec.2 (T₁ P).c (T₁ P).regular
    (Wing.single_line W D hG δ σ C (E₁) ha hl) (H.bottom_line a₁.regular) a₁.value

theorem imageEquation (ch : H.diagram.Chambers) (pres : H.diagram.upper.Presentations e)
    (prod : H.LocalProducts ch) (dual : X.ResidualDual)
    {J : H.diagram.upper.Images e}
    (hc : UpperSeries.Images.Comparison.{u,v,z,v,v} X J)
    (hb : Function.Bijective (J.maximal 0))
    (a : (J.diagram.compact.fiber 0).Identification) (hn : a.Natural) :
    J.diagram.UnitEquation J.bottom X.ratio a :=
  J.diagram.unitEquation_of J.bottom X.ratio a hn ⟨hb, H.atZero ch hc pres prod hb.1 dual⟩

set_option maxHeartbeats 900000
include E hl in
/-- The same unique nonzero scalar occurs in the paired equation and,
inverted, in the comparison on the image and in the unpaired equation. -/
theorem tensorEquation (a₁ : H.RefinedScale (X := X) ψ τ inv)
    (P : ReflectionInput.{z,u,v,x,y,i,j} (I₀) (w₁) (μ₁) ψ τ inv)
    (Q : H.TensorData (X := X) W δ σ q p ev U)
    (R : Subring F) (hK : ∀ x, x ∈ C.K ↔
      integralEntries R (ρ.rationalMatrix x) ∧ integralEntries R (ρ.rationalMatrix x⁻¹))
    (ch : H.diagram.Chambers) (pres : H.diagram.upper.Presentations e)
    (prod : H.LocalProducts ch) (dual : X.ResidualDual)
    (φ : (H.diagram.w₂.act ((A₂₀).family 0)).Equiv ((A₂₀).family 0))
    (ε₁ : IntegralDiagram.outerIdentification (Z₀) (w₁))
    (hχ : H.diagram.P₂.FixedRay H.diagram.w₂ (p₀)) (sc : H.ReorderScales (X := X))
    (pure : ∀ u t, Q.left.evaluate (U u ⊗ₜ[ℂ] t) =
      H.diagram.middleValue e φ (Q.right.evaluate (u ⊗ₜ[ℂ] t)))
    (chart : ∀ u t, ε₁ (ev.symm (q u ⊗ₜ[ℂ] p t)) = ev.symm (q (U u) ⊗ₜ[ℂ] p t)) :
    let J := H.tensorImages (X := X) ψ τ inv W δ σ ha P Q
    let a := H.diagram.markedIdent (Z := Z₀) (w := w₁) e
      Q.columns φ ε₁ (S₂ P)
    J.diagram.UnitEquation J.bottom X.ratio a := by
  let J := H.tensorImages (X := X) ψ τ inv W δ σ ha P Q
  let a := H.diagram.markedIdent (Z := Z₀) (w := w₁) e
    Q.columns φ ε₁ (S₂ P)
  have hn := Q.continued φ ε₁ hχ (H.diagram.reorder_regular e pres) sc pure chart (S₂ P)
  have hc := H.tensorComparison (X := X) ψ τ inv W δ σ E ha hl a₁ P Q R hK
  have hb := H.onSections_bijective (X := X) ψ τ inv W δ σ ha P
  exact H.imageEquation (X := X) (J := J) ch pres prod dual hc hb a hn

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
