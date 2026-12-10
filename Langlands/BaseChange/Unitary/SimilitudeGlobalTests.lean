import Langlands.BaseChange.Unitary.SimilitudeGlobalDatum
import Langlands.Global.PositiveRealTorusCurve
import Langlands.TraceFormula.GroupSchemeCompactQuotientTraceFormulaProof
import Langlands.TraceFormula.GroupSchemeSimpleTwistedTraceFormula
import Langlands.TraceFormula.CompactTwistedTraceGeometry
import Langlands.TraceFormula.SingleOrbitGeometricTrace
import Langlands.TraceFormula.AdelicFiniteSchwartzTensor
import Langlands.TraceFormula.FinitePlacePositiveTensor
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.GroupScheme.Torus.Lattice
import Langlands.HarmonicAnalysis.TorusFourierInversion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Regular tests on the compact adelic similitude quotients -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Topology
open _root_.Algebra
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.HarmonicAnalysis
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj CompactlySupported NNReal

namespace Langlands.BaseChange.Unitary

private local instance (k : Type) [Field k] [NumberField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] : MeasurableSpace (FiniteAdelicGroupPoints k G) := borel _

private local instance (k : Type) [Field k] [NumberField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] : MeasurableSpace (InfiniteAdelicGroupPoints k G) := borel _

section StableNorm

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

/-- Coefficient extension to an algebraic closure of the test field. -/
abbrev geometricPointMap (G : GroupScheme (Spec (CommRingCat.of k))) :=
  G.affinePointMap (CommAlgCat.ofHom ((Algebra.ofId F (AlgebraicClosure F)).restrictScalars k))

/-- Geometric conjugacy of two points over the same field. -/
def SimilitudeStablyConjugate (x y : G.affinePoints (CommAlgCat.of k F)) : Prop :=
  IsTwistedConjugate ⊤ (MonoidHom.id _) (geometricPointMap G x) (geometricPointMap G y)

/-- The noncommutative cyclic product, in generator order. -/
def similitudeOrderedNorm {X : Type} [Group X] (θ : X →* X) (l : ℕ) (x : X) : X :=
  ((List.range l).map (fun j => (θ^[j]) x)).prod

/-- The ordered norm is geometrically conjugate to the diagonal image of the base point. -/
def IsSimilitudeStableNorm (j : G ⟶ H) (τ : Aut H) (l : ℕ)
    (g : G.affinePoints (CommAlgCat.of k F)) (u : H.affinePoints (CommAlgCat.of k F)) : Prop :=
  SimilitudeStablyConjugate
    (similitudeOrderedNorm (H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k F)) l u)
    (G.affinePointsTarget j (CommAlgCat.of k F) g)

end StableNorm

section Regular

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The centralizer is represented by a closed torus on every affine test. -/
def IsSimilitudeCentralizerTorus (g : G.affinePoints (CommAlgCat.of F F))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ G) : Prop :=
  IsTorus T.toGrp ∧ IsClosedSubgroup t ∧
    ∀ A : CommAlgCat (CommRingCat.of F),
      (GroupScheme.affinePointsTarget T.toGrp t A).range =
        twistedCentralizer (MonoidHom.id _) (G.affinePointMap
          (CommAlgCat.ofHom (Algebra.ofId F A)) g)

/-- Regular semisimplicity, with ellipticity measured modulo the scalar split torus. -/
def IsSimilitudeRegular (i : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (elliptic : Bool) (g : G.affinePoints (CommAlgCat.of F F)) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G),
    IsSimilitudeCentralizerTorus g t ∧
      (elliptic = true → ∃ a : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp,
        a ≫ t = i ∧ IsSplitComponent a)

end Regular

section LocalTests

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {X : Type} [Group X]

/-- One representative of each rational twisted class in the specified fibre. -/
structure SimilitudeFibreRepresentatives (θ : X →* X) (p : X → Prop) where
  count : ℕ
  point : Fin count → X
  mem_fibre : ∀ a, p (point a)
  distinct : ∀ a b, IsTwistedConjugate ⊤ θ (point a) (point b) → a = b
  covers : ∀ x, p x → ∃ a, IsTwistedConjugate ⊤ θ (point a) x

variable [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]

/-- Quotient Haar measures for local orbital integrals. -/
structure SimilitudeLocalOrbitalMeasures (θ : X →* X) (mu : Measure X) where
  haar : mu.IsHaarMeasure
  rightInvariant : mu.IsMulRightInvariant
  centralizer : ∀ x, Measure (twistedCentralizer θ x)
  centralizerHaar : ∀ x, (centralizer x).IsHaarMeasure
  centralizerRightInvariant : ∀ x, (centralizer x).IsMulRightInvariant
  quotient : ∀ x, Measure (LeftQuotient (twistedCentralizer θ x))
  compatible : ∀ x, letI := rightInvariant
    letI := centralizerRightInvariant x
    IsCompatible (twistedCentralizer θ x) mu (centralizer x) (quotient x)

def SimilitudeLocalOrbitalMeasures.value {θ : X →* X} {mu : Measure X}
    (m : SimilitudeLocalOrbitalMeasures θ mu) (f : X → ℂ) (x : X) : ℂ :=
  twistedOrbitalIntegral θ x (m.quotient x) f

end LocalTests

section PlaceTests

variable {k : Type} [Field k] [NumberField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]
  (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (j : G ⟶ H) (τ : Aut H) (l : ℕ)
  (v : Langlands.Global.FinitePlace k)

local notation "Fv" => FiniteCompletion k v
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)
local notation "Hv" => PlaceGroupPoints k H (Sum.inr v)
local notation "θv" => H.affinePointsTarget τ.asIso.hom (placeCompletion k (Sum.inr v))

/-- Regularity after actual scalar extension to the completion. Ellipticity requires the
scalar to be the split component of the local centralizer. -/
def IsSimilitudeRegularAt (elliptic : Bool) (g : Gv) : Prop :=
  let s := Spec.algebraMap k Fv
  ∃ (i' : (Gm (Spec (CommRingCat.of Fv))).toGrp ≅ (GroupScheme.baseChange s).obj
      (Gm (Spec (CommRingCat.of k))).toGrp),
    IsSimilitudeRegular (i'.hom ≫ (GroupScheme.baseChange s).map i) elliptic
      (affinePointsBaseChangeMulEquiv k Fv Fv G g)

/-- Ordinary stable conjugacy transports Haar by the centralizer isomorphism
induced by a geometric conjugator. -/
def SimilitudeOrdinaryMeasureTransport {mu : Measure Gv}
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id Gv) mu) (g x : Gv) : Prop :=
  let liftG := geometricPointMap (k := k) (F := Fv) G
  ∃ (e : twistedCentralizer (MonoidHom.id Gv) g ≃ₜ* twistedCentralizer (MonoidHom.id Gv) x)
    (c : G.affinePoints (CommAlgCat.of k (AlgebraicClosure Fv))),
    c⁻¹ * liftG g * c = liftG x ∧
    (∀ a : twistedCentralizer (MonoidHom.id Gv) g,
      c⁻¹ * liftG a.val * c = liftG (e a).val) ∧
    Measure.map e (m.centralizer g) = m.centralizer x

/-- Norm matching transports the same ordinary centralizer measure to the
twisted centralizer through the geometric comparison with the ordered norm. -/
def SimilitudeNormMeasureTransport {mu : Measure Gv} {mu' : Measure Hv}
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id Gv) mu)
    (m' : SimilitudeLocalOrbitalMeasures θv mu') (g : Gv) (u : Hv) : Prop :=
  let liftH := geometricPointMap (k := k) (F := Fv) H
  let diag := G.affinePointsTarget j (placeCompletion k (Sum.inr v))
  ∃ (e : twistedCentralizer (MonoidHom.id Gv) g ≃ₜ* twistedCentralizer θv u)
    (c : H.affinePoints (CommAlgCat.of k (AlgebraicClosure Fv))),
    c⁻¹ * liftH (diag g) * c = liftH (similitudeOrderedNorm θv l u) ∧
    (∀ a : twistedCentralizer (MonoidHom.id Gv) g,
      c⁻¹ * liftH (diag a.val) * c = liftH (e a).val) ∧
    Measure.map e (m.centralizer g) = m'.centralizer u

/-- Compatible measures on the regular norm fibres. When comparison is required the
full stable sums agree. At a stabilizing place each individual value is constant
within its fibre. -/
def SimilitudeLocalTestsMatch
    {mu : Measure Gv} {mu' : Measure Hv}
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id Gv) mu)
    (m' : SimilitudeLocalOrbitalMeasures θv mu')
    (stabilizing : Bool) (f : Gv → ℂ) (φ : Hv → ℂ) (compare : Bool := true) : Prop :=
  ∀ g : Gv, IsSimilitudeRegularAt i v false g →
    (∀ x, SimilitudeStablyConjugate g x → SimilitudeOrdinaryMeasureTransport v m g x) ∧
    (∀ u, IsSimilitudeStableNorm j τ l g u → SimilitudeNormMeasureTransport j τ l v m m' g u) ∧
    ∃ (a : SimilitudeFibreRepresentatives (MonoidHom.id Gv) (SimilitudeStablyConjugate g))
      (b : SimilitudeFibreRepresentatives θv (fun u => IsSimilitudeStableNorm j τ l g u)),
      (compare = true → (∑ s, m.value f (a.point s)) = (∑ s, m'.value φ (b.point s))) ∧
      (stabilizing = true →
        (∀ x, SimilitudeStablyConjugate g x → m.value f x = m.value f g) ∧
        (∀ x y, IsSimilitudeStableNorm j τ l g x → IsSimilitudeStableNorm j τ l g y →
          m'.value φ x = m'.value φ y))

/-- The elliptic cutoff and norm-locus condition on the two local supports. -/
def SimilitudeRegularEllipticCutoff (f : Gv → ℂ) (φ : Hv → ℂ) : Prop :=
  (∀ g ∈ tsupport f, IsSimilitudeRegularAt i v true g) ∧
  (∀ u ∈ tsupport φ, ∃ g : Gv,
    IsSimilitudeRegularAt i v true g ∧ IsSimilitudeStableNorm j τ l g u)

end PlaceTests

section TraceInputs

variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))
local notation "H₁" => normOneSubgroup k G
local notation "Γ" => rationalNormOneSubgroup k G

/-- The diagonal measure dr/r, obtained by transporting Lebesgue measure by the
scalar exponential with trivial finite components. -/
def similitudeDiagonalHaar : Measure (intrinsicSubgroup k T) :=
  Measure.map (expCurve T e (fun _ : PUnit => 1)) (volume : Measure ℝ)

/-- The comparison of rational characters and the compact scalar quotient needed by
both trace formulas. -/
structure SimilitudeTraceNormalization : Prop where
  injective : Function.Injective (characterRestrict i)
  finiteIndex : (characterRestrict i).range.FiniteIndex
  central : IsCentral i
  rightInvariant : (Measure.haar : Measure H₁).IsMulRightInvariant
  compact : CompactSpace (PositiveRationalQuotient k G T i)

/-- Central averaging on the actual norm-one subgroup. -/
def similitudeCentralAverage (d : SimilitudeTraceNormalization k G i)
    (f : AdelicGroupPoints k G → ℂ) : H₁ → ℂ :=
  letI := d.finiteIndex
  normOnePositiveAverage k G T i (normalizedPositiveHaarMeasure k G T i d.injective PUnit e d.central) f

/-- The actual integrated right action on the positive scalar quotient. -/
abbrev similitudeIntegratedAction (d : SimilitudeTraceNormalization k G i)
    (f : C_c(AdelicGroupPoints k G, ℂ)) :=
  letI := d.finiteIndex
  letI := d.rightInvariant
  haarQuotientL2IntegratedAction k G T i d.injective PUnit e d.central Measure.haar f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

/-- The ordinary formula can be applied to each of these convolution summands. -/
def SimilitudeFiniteConvolutionSum (f : C_c(AdelicGroupPoints k G, ℂ)) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → C_c(AdelicGroupPoints k G, ℂ)),
    ∀ x, f x = ∑ s, ∫ y, a s y * b s (y⁻¹ * x) ∂(Measure.haar : Measure (AdelicGroupPoints k G))

/-- Exactly the cover, distinctness, closed-orbit and compact centralizer conditions of the
simple twisted formula, with all representatives on the regular locus. -/
structure SimilitudeTraceRepresentatives (θ : H₁ ≃ₜ* H₁)
    (fOne : H₁ → ℂ) (regular : H₁ → Prop) extends
    ContributingTwistedClasses Γ θ.toMonoidHom fOne where
  regularPoint : ∀ s, regular (representative s : H₁)
  closedOrbit : ∀ s, IsClosed (TwistedOrbit θ (representative s : H₁))
  compactCentralizer : ∀ s,
    CompactSpace (LeftQuotient ((Γ).subgroupOf (twistedCentralizer θ (representative s : H₁))))

/-- The finite geometric expansion with the measures of the simple trace formula. -/
def SimilitudeTraceExpansion (θ : H₁ ≃ₜ* H₁) (fOne : H₁ → ℂ) (regular : H₁ → Prop)
    (trace : ℂ) : Prop :=
  ∃ r : SimilitudeTraceRepresentatives k G θ fOne regular,
    let M s := TwistedGeometricMeasures Γ θ (r.representative s : H₁) Measure.haar
    (∀ s, Nonempty (M s)) ∧ ∀ m : ∀ s, M s,
      (∀ s, (m s).rational Set.univ ≠ ⊤ ∧
        Integrable (twistedOrbitFunction θ (r.representative s : H₁) fOne) (m s).orbital) ∧
      trace = ∑ s, (m s).term fOne

local notation "ΓA" => positiveRationalSubgroup k G T i
local notation "mQ" => positiveRationalQuotientHaarMeasure k G T i

/-- The generator fixes the positive scalars and induces a measure-preserving
automorphism on the positive rational quotient. -/
structure SimilitudeTwistNormalization (τ : Aut G) : Prop where
  finiteOrder : IsOfFinOrder τ
  fixesScalar : i ≫ τ.asIso.hom = i
  preservesSubgroup : ∀ x, adelicAut k τ x ∈ ΓA ↔ x ∈ ΓA
  preservesMeasure :
    MeasurePreserving (quotientAutomorphism ΓA (adelicAut k τ) preservesSubgroup).symm mQ mQ

/-- Pullback by the inverse of the actual generator on the adelic quotient. -/
abbrev similitudeTwistAction {τ : Aut G} (d : SimilitudeTwistNormalization k G i τ) :=
  twistOperator ΓA (adelicAut k τ) d.preservesSubgroup mQ d.preservesMeasure

end TraceInputs

section TensorTests

variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Gf" => FiniteAdelicGroupPoints k G
local notation "G∞" => InfiniteAdelicGroupPoints k G
local notation "Gv" => fun v : Langlands.Global.FinitePlace k => PlaceGroupPoints k G (Sum.inr v)

/-- A restricted-product finite level and the compatible product Haar measures. -/
structure SimilitudeTensorLevel (S : Finset (Langlands.Global.FinitePlace k)) where
  level : ∀ v, OpenSubgroup (Gv v)
  compactLevel : ∀ v, IsCompact (level v : Set (Gv v))
  compactProduct : IsCompact {x : Gf | ∀ v, finiteTensorProjection k G v x ∈ level v}
  openProduct : IsOpen {x : Gf | ∀ v, finiteTensorProjection k G v x ∈ level v}
  finiteMeasure : Measure Gf
  infiniteMeasure : Measure G∞
  finiteHaar : finiteMeasure.IsHaarMeasure
  infiniteHaar : infiniteMeasure.IsHaarMeasure
  localMeasure : ∀ v, Measure (Gv v)
  unitVolume : ∀ v ∉ S, localMeasure v (level v) = 1
  productMeasure :
    Measure.map (split k G) (Measure.haar : Measure (AdelicGroupPoints k G)) =
      infiniteMeasure.prod finiteMeasure
  finiteProductMeasure : ∀ (T : Finset (Langlands.Global.FinitePlace k)),
    S ⊆ T → ∀ A : ∀ v, Set (Gv v), (∀ v ∈ T, MeasurableSet (A v)) →
      finiteMeasure {x : Gf |
        (∀ v ∈ T, finiteTensorProjection k G v x ∈ A v) ∧
        (∀ v ∉ T, finiteTensorProjection k G v x ∈ level v)} =
        ∏ v ∈ T, localMeasure v (A v)

/-- The joint archimedean function, retained local functions and volume-one units
give the value at an actual adelic point. -/
structure SimilitudeTensorTest {S : Finset (Langlands.Global.FinitePlace k)}
    (U : SimilitudeTensorLevel k G S) where
  arch : C_c(G∞, ℂ)
  atFinite : ∀ v, SchwartzBruhat (Gv v)
  global : C_c(AdelicGroupPoints k G, ℂ)
  biLevel : ∀ v (a b : U.level v) (x : Gv v), atFinite v (a * x * b) = atFinite v x
  unitAway : ∀ v ∉ S, ∀ x, atFinite v x = (U.level v : Set (Gv v)).indicator 1 x
  tensor : ∀ x, global x = arch (infinite k G x) *
    {y : AdelicGroupPoints k G | ∀ v ∉ S, atPlace k G (.inr v) y ∈ U.level v}.indicator
      (fun y => ∏ v ∈ S, atFinite v (atPlace k G (.inr v) y)) x
  archConvolutions : ∃ (m : ℕ) (a b : Fin m → C_c(G∞, ℂ)),
    ∀ x, arch x = ∑ s, ∫ y, a s y * b s (y⁻¹ * x) ∂U.infiniteMeasure

end TensorTests

section ArchimedeanTests

/-- The positive scalar coordinates of the real point group. -/
abbrev SimilitudeArchScalars (I : Type) := I → ℝ≥0ˣ

/-- The compact unitary factors of the real point group. -/
abbrev SimilitudeArchCompact (I : Type) (n : ℕ) :=
  I → Matrix.unitaryGroup (Fin n) ℂ

/-- The torus of real scalars modulo the diagonal and the unit lattice. -/
abbrev SimilitudeArchScalarTorus (I : Type) [Fintype I] :=
  Fin (Fintype.card I - 1) → Circle

local notation "Scalars" => SimilitudeArchScalars
local notation "CompactFactors" => SimilitudeArchCompact
local notation "ScalarTorus" => SimilitudeArchScalarTorus

local instance (n : ℕ) : MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ) := borel _
local instance (n : ℕ) : BorelSpace (Matrix.unitaryGroup (Fin n) ℂ) := ⟨rfl⟩

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Real scalar and compact coordinates, with a quotient of the positive scalars. -/
structure SimilitudeArchimedeanChart
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (I : Type) [Fintype I] (n : ℕ) where
  coordinates : InfiniteAdelicGroupPoints k G ≃ₜ* (Scalars I × CompactFactors I n)
  diagonal :
    Set.range (fun a => coordinates (infinite k G
      (positivePointMap k G (Gm (Spec (CommRingCat.of k))) i a))) =
      Set.range (fun r : ℝ≥0ˣ => ((fun _ : I => r), (1 : CompactFactors I n)))
  torus : Scalars I →ₜ* ScalarTorus I
  torusSurjective : Function.Surjective torus
  measureScalar : Measure (Scalars I)
  measureScalarHaar : measureScalar.IsHaarMeasure
  measureCompact : Measure (CompactFactors I n)
  measureCompactHaar : measureCompact.IsHaarMeasure
  measureCompactProbability : IsProbabilityMeasure measureCompact
  measureTorus : Measure (ScalarTorus I)
  measureTorusHaar : measureTorus.IsHaarMeasure
  measureTorusProbability : IsProbabilityMeasure measureTorus

variable {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
  {I : Type} [Fintype I] {n : ℕ} {S : Finset (Langlands.Global.FinitePlace k)}

/-- The chart carries archimedean Haar to product Haar. Its scalar kernel
acts trivially on the quotient at the specified finite level. -/
def SimilitudeArchimedeanChart.AtLevel (a : SimilitudeArchimedeanChart i I n)
    (U : SimilitudeTensorLevel k G S) : Prop :=
  Measure.map a.coordinates U.infiniteMeasure = a.measureScalar.prod a.measureCompact ∧
  ∀ x : Scalars I, a.torus x = 1 →
    ∃ b : FiniteAdelicGroupPoints k G,
      (∀ v, finiteTensorProjection k G v b ∈ U.level v) ∧
      pair k G (a.coordinates.symm (x, 1)) b ∈
        positiveRationalSubgroup k G (Gm (Spec (CommRingCat.of k))) i

/-- A compact type at each real factor and one character of the scalar torus. -/
structure SimilitudeArchimedeanSector (I : Type) [Fintype I] (n : ℕ) where
  dimension : I → ℕ
  dimension_pos : ∀ v, 0 < dimension v
  compactType : ∀ v, Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) (Fin (dimension v) → ℂ)
  continuousType : ∀ v (a b : Fin (dimension v)),
    Continuous (fun x => compactType v x (Pi.single a 1) b)
  irreducible : ∀ v (P : Submodule ℂ (Fin (dimension v) → ℂ)),
    (∀ x y, y ∈ P → compactType v x y ∈ P) → P = ⊥ ∨ P = ⊤
  character : ScalarTorus I →ₜ* Circle

/-- The product of the compact character projectors for probability Haar. -/
def SimilitudeArchimedeanSector.compactProjector {I : Type} [Fintype I] {n : ℕ}
    (a : SimilitudeArchimedeanSector I n) (x : CompactFactors I n) : ℂ :=
  ∏ v, (a.dimension v : ℂ) *
    star (LinearMap.trace ℂ (Fin (a.dimension v) → ℂ) (a.compactType v (x v)))

/-- Project to the scalar character and compact type. The scalar lift pushes
forward to the conjugate character on the compact torus. -/
def IsSimilitudeArchimedeanProjection (d : SimilitudeArchimedeanChart i I n)
    (a : SimilitudeArchimedeanSector I n)
    (f : C_c(InfiniteAdelicGroupPoints k G, ℂ)) : Prop :=
  ∃ h : C_c(Scalars I, ℂ),
    (∀ x, f (d.coordinates.symm x) = h x.1 * a.compactProjector x.2) ∧
    ∀ q : C(ScalarTorus I, ℂ),
      (∫ x, h x * q (d.torus x) ∂d.measureScalar) =
        ∫ z, star (a.character z : ℂ) * q z ∂d.measureTorus

/-- Repeat the compact types along each cyclic orbit of real places. -/
def SimilitudeArchimedeanSector.repeatTypes {I : Type} [Fintype I] {n l : ℕ}
    (a : SimilitudeArchimedeanSector I n) (χ : ScalarTorus (I × Fin l) →ₜ* Circle) :
    SimilitudeArchimedeanSector (I × Fin l) n where
  dimension v := a.dimension v.1
  dimension_pos v := a.dimension_pos v.1
  compactType v := a.compactType v.1
  continuousType v := a.continuousType v.1
  irreducible v := a.irreducible v.1
  character := χ

end ArchimedeanTests

section GlobalTests

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [IsTotallyReal L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "V" => Langlands.Global.FinitePlace k
local notation "I" => NumberField.InfinitePlace k

private local instance : DecidableEq V := Classical.decEq _

/-- Finite-place transfer and the regular cutoff for the actual norm fibres.
The option to leave the test at the prescribed place free is used in extraction. -/
structure SimilitudeGlobalFiniteMatch {S : Finset V}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W)
    (awayFromPrescribed : Bool := false) where
  retained : D.v₀ ∈ S ∧ D.v₁ ∈ S ∧ D.vD ∈ S
  generatorLevel : ∀ v,
    (W.level v).toSubgroup.map
      (GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v))) =
        (W.level v).toSubgroup
  baseMeasures : ∀ v, SimilitudeLocalOrbitalMeasures (MonoidHom.id _) (U.localMeasure v)
  twistedMeasures : ∀ v, SimilitudeLocalOrbitalMeasures
    (GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v))) (W.localMeasure v)
  matching : ∀ v, SimilitudeLocalTestsMatch iG j τ l v (baseMeasures v) (twistedMeasures v)
    (decide (v = D.v₁)) (f.atFinite v) (φ.atFinite v)
    (decide (awayFromPrescribed = false ∨ v ≠ D.v₀))
  cutoff : SimilitudeRegularEllipticCutoff iG j τ l D.v₁ (f.atFinite D.v₁) (φ.atFinite D.v₁)

/-- The norm on positive scalar coordinates, multiplying along each real cycle. -/
def similitudeArchScalarNorm {J : Type} (l : ℕ) (x : SimilitudeArchScalars (J × Fin l)) :
    SimilitudeArchScalars J :=
  fun v => ∏ s : Fin l, x (v, s)

/-- Real charts compatible with the diagonal inclusion, cyclic action and scalar norm. -/
structure SimilitudeGlobalArchimedeanCharts where
  base : SimilitudeArchimedeanChart iG I n
  extension : SimilitudeArchimedeanChart iH (I × Fin l) n
  diagonalUnit : ∀ x : InfiniteAdelicGroupPoints k G,
    extension.coordinates (GroupScheme.affinePointsTarget G j
      (CommAlgCat.of k (InfiniteAdeleRing k)) x) =
        (fun v => (base.coordinates x).1 v.1, fun v => (base.coordinates x).2 v.1)
  cyclicAction : ∀ x : InfiniteAdelicGroupPoints k H,
    extension.coordinates (GroupScheme.affinePointsTarget H (τ).asIso.hom
      (CommAlgCat.of k (InfiniteAdeleRing k)) x) =
        (fun v => (extension.coordinates x).1 (v.1, finRotate l v.2),
          fun v => (extension.coordinates x).2 (v.1, finRotate l v.2))
  torusNorm : SimilitudeArchScalarTorus (I × Fin l) →ₜ* SimilitudeArchScalarTorus I
  torusNorm_surjective : Function.Surjective torusNorm
  torusNorm_compatible : ∀ a,
    torusNorm (extension.torus a) = base.torus (similitudeArchScalarNorm l a)
  torusNorm_haar : Measure.map torusNorm extension.measureTorus = base.measureTorus

/-- The archimedean norm in the real charts, with compact multiplication in cyclic order. -/
def similitudeRealNorm (d : SimilitudeGlobalArchimedeanCharts D)
    (x : InfiniteAdelicGroupPoints k H) : InfiniteAdelicGroupPoints k G :=
  let a := d.extension.coordinates x
  d.base.coordinates.symm (similitudeArchScalarNorm l a.1,
    fun v => (List.ofFn (fun s : Fin l => a.2 (v, s))).prod)

/-- The archimedean transfer is pushforward under the cyclic product against
ordinary conjugation-invariant tests, using the product Haar measures. -/
def SimilitudeArchimedeanMatch {S : Finset V}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    (d : SimilitudeGlobalArchimedeanCharts D)
    (f : SimilitudeTensorTest k G (S := S) U) (φ : SimilitudeTensorTest k H (S := S) W) : Prop :=
  ∀ q : C_c(InfiniteAdelicGroupPoints k G, ℂ), (∀ x y, q (y⁻¹ * x * y) = q x) →
    (∫ x, f.arch x * q x ∂U.infiniteMeasure) =
      ∫ x, φ.arch x * q (similitudeRealNorm D d x) ∂W.infiniteMeasure

/-- Any regular elliptic norm at the stabilizing place admits a matching bump
pair with nonzero orbital integrals there. -/
def SimilitudeStabilizingBumps : Prop :=
  let v := D.v₁
  let Gv := PlaceGroupPoints k G (.inr v)
  let Hv := PlaceGroupPoints k H (.inr v)
  let θv := GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v))
  ∀ (g : Gv) (u : Hv), IsSimilitudeRegularAt iG v true g → IsSimilitudeStableNorm j τ l g u →
    ∃ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id Gv) (Measure.haar : Measure Gv))
      (m' : SimilitudeLocalOrbitalMeasures θv (Measure.haar : Measure Hv))
      (f : SchwartzBruhat Gv) (φ : SchwartzBruhat Hv),
      SimilitudeLocalTestsMatch iG j τ l v m m' true f φ ∧
      SimilitudeRegularEllipticCutoff iG j τ l v f φ ∧ m.value f g ≠ 0 ∧ m'.value φ u ≠ 0

/-- Regularity of an ordinary rational trace representative at the cutoff place. -/
def IsSimilitudeOrdinaryTraceRepresentative (x : normOneSubgroup k G) : Prop :=
  IsSimilitudeRegularAt iG D.v₁ true (atPlace k G (.inr D.v₁) x)

/-- The twisted trace representative has regular elliptic norm at the cutoff place. -/
def IsSimilitudeTwistedTraceRepresentative (x : normOneSubgroup k H) : Prop :=
  ∃ g : PlaceGroupPoints k G (.inr D.v₁),
    IsSimilitudeRegularAt iG D.v₁ true g ∧
      IsSimilitudeStableNorm j τ l g (atPlace k H (.inr D.v₁) x)

/-- Conversion from the two positive measures in the trace formulas to dr/r,
and pushforward under the l-th power in these two normalizations. -/
def SimilitudeDiagonalHaarComparison
    (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH) : Prop :=
  letI := d.finiteIndex
  letI := d'.finiteIndex
  let cG := decompositionHaarScalar k G T iG d.injective PUnit e d.central
  let cH := decompositionHaarScalar k H T iH d'.injective PUnit e d'.central
  let diagonal := similitudeDiagonalHaar k
  let ρG := normalizedPositiveHaarMeasure k G T iG d.injective PUnit e d.central
  let ρH := normalizedPositiveHaarMeasure k H T iH d'.injective PUnit e d'.central
  let power := fun a : intrinsicSubgroup k T => a ^ l
  (∃ c₀ : ℝ≥0, 0 < c₀ ∧ positiveHaarMeasure k T PUnit e = c₀ • diagonal ∧
    ρG = (c₀ / cG) • diagonal ∧ ρH = (c₀ / cH) • diagonal) ∧
  Measure.map power diagonal = (l : ℝ≥0)⁻¹ • diagonal ∧
  Measure.map power ρH = (cG / ((l : ℝ≥0) * cH)) • ρG

/-- The actual trace inputs and finite geometric expansions for an admissible test pair. -/
def SimilitudeGlobalTraceInputs
    (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    (σ : SimilitudeTwistNormalization k H iH τ)
    (f : C_c(AdelicGroupPoints k G, ℂ)) (φ : C_c(AdelicGroupPoints k H, ℂ)) : Prop :=
  let R := similitudeIntegratedAction k G iG d f
  let R' := similitudeIntegratedAction k H iH d' φ
  let Rσ := R'.comp (similitudeTwistAction k H iH σ)
  SimilitudeFiniteConvolutionSum k G f ∧ IsTraceClass R ∧ IsTraceClass R' ∧ IsTraceClass Rσ ∧
    SimilitudeTraceExpansion k G (ContinuousMulEquiv.refl _) (similitudeCentralAverage k G iG d f)
      (IsSimilitudeOrdinaryTraceRepresentative D) (operatorTrace R) ∧
    SimilitudeTraceExpansion k H (normOneAut k τ) (similitudeCentralAverage k H iH d' φ)
      (IsSimilitudeTwistedTraceRepresentative D) (operatorTrace Rσ)

/-- At fixed finite levels, projection to a real compact type and scalar
character has finite rank. A compact type moved by the generator has zero twisted trace. -/
def SimilitudeArchimedeanFiniteSpectra {S : Finset V}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    (a : SimilitudeGlobalArchimedeanCharts D)
    (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    (σ : SimilitudeTwistNormalization k H iH τ)
    (f : SimilitudeTensorTest k G (S := S) U) (φ : SimilitudeTensorTest k H (S := S) W) : Prop :=
  (∀ p, IsSimilitudeArchimedeanProjection a.base p f.arch →
    FiniteDimensional ℂ (similitudeIntegratedAction k G iG d f.global).toLinearMap.range) ∧
  ∀ p, IsSimilitudeArchimedeanProjection a.extension p φ.arch →
    let R := similitudeIntegratedAction k H iH d' φ.global
    let Rσ := R.comp (similitudeTwistAction k H iH σ)
    FiniteDimensional ℂ R.toLinearMap.range ∧ FiniteDimensional ℂ Rσ.toLinearMap.range ∧
    ((∃ x : SimilitudeArchCompact (I × Fin l) n,
      p.compactProjector (fun v => x (v.1, finRotate l v.2)) ≠ p.compactProjector x) →
      operatorTrace Rσ = 0)

/-- At a given finite test tuple, the projected archimedean tests are available
with matching pushforward. An upper character outside norm pullbacks has zero
lower integrated action. -/
def SimilitudeArchimedeanTestReplacement {S : Finset V}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    (a : SimilitudeGlobalArchimedeanCharts D)
    (d : SimilitudeTraceNormalization k G iG)
    (f : SimilitudeTensorTest k G (S := S) U) (φ : SimilitudeTensorTest k H (S := S) W) : Prop :=
  ∀ (p : SimilitudeArchimedeanSector I n) (χ : SimilitudeArchScalarTorus (I × Fin l) →ₜ* Circle),
    ∃ (f' : SimilitudeTensorTest k G U) (φ' : SimilitudeTensorTest k H W),
      f'.atFinite = f.atFinite ∧ φ'.atFinite = φ.atFinite ∧
      SimilitudeArchimedeanMatch D a f' φ' ∧
      IsSimilitudeArchimedeanProjection a.extension (p.repeatTypes χ) φ'.arch ∧
      (∀ ζ : SimilitudeArchScalarTorus I →ₜ* Circle, χ = ζ.comp a.torusNorm →
        IsSimilitudeArchimedeanProjection a.base { p with character := ζ } f'.arch) ∧
      ((¬ ∃ ζ : SimilitudeArchScalarTorus I →ₜ* Circle, χ = ζ.comp a.torusNorm) →
        similitudeIntegratedAction k G iG d f'.global = 0)

/-- The regular finite tests, real projections and simple trace expansions on
the compact similitude quotients. -/
def SimilitudeStableBaseChangeGlobalTests : Prop :=
  SimilitudeStabilizingBumps D ∧
  ∃ (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    (σ : SimilitudeTwistNormalization k H iH τ),
    SimilitudeDiagonalHaarComparison D d d' ∧
    ∀ (S : Finset V) (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S),
      ∃ a : SimilitudeGlobalArchimedeanCharts D,
        a.base.AtLevel U ∧ a.extension.AtLevel W ∧
        ∀ (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W) (awayFromPrescribed : Bool),
          Nonempty (SimilitudeGlobalFiniteMatch D f φ awayFromPrescribed) →
          SimilitudeArchimedeanTestReplacement D a d f φ ∧
          SimilitudeArchimedeanFiniteSpectra D a d d' σ f φ ∧
          (SimilitudeArchimedeanMatch D a f φ → SimilitudeGlobalTraceInputs D d d' σ f.global φ.global)

end GlobalTests

end Langlands.BaseChange.Unitary
