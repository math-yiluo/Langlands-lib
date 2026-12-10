import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.BaseChange.Unitary.SimilitudeSphericalTraceReplacement
import Langlands.BaseChange.Unitary.SimilitudeRegularClasses
import Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent

/-! # The trace comparison for regular similitude base change -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.Shimura (CompactOpenLevel)
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open scoped BigOperators CategoryTheory.MonObj CompactlySupported ENNReal NNReal Topology

namespace Langlands.BaseChange.Unitary

/-- The upper-to-lower trace coefficient with a common positive scalar Haar
measure on the two centralizers. -/
def similitudeTraceComparisonScalar (n l : ℕ) : ℂ :=
  ((l : ℂ) * (Nat.gcd (Nat.gcd 2 n) l : ℂ))⁻¹

section Global

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [IsTotallyReal L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "iH" => restrictedScalarTorus D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator

/-- Norm matching on the full groups respects the two norm-one sections.
On the positive diagonal factor the ordered norm is the l-th power. -/
def SimilitudePositiveCentreNorm : Prop :=
  (∀ a : intrinsicSubgroup k T,
    similitudeOrderedNorm (adelicAut k τ).toMonoidHom l (positivePointMap k H T iH a) =
      AdelicGroupPoints.map k G H j (positivePointMap k G T iG (a ^ l))) ∧
  (∀ (x : AdelicGroupPoints k G) (y : AdelicGroupPoints k H),
    (∀ v : NumberField.InfinitePlace k, IsSimilitudeStableNorm (k := k) (F := v.Completion) j τ l
      (atPlace k G (.inl v) x) (atPlace k H (.inl v) y)) →
    (∀ v : Langlands.Global.FinitePlace k, IsSimilitudeStableNorm (k := k)
      (F := FiniteCompletion k v) j τ l (atPlace k G (.inr v) x) (atPlace k H (.inr v) y)) →
    (x ∈ normOneSubgroup k G ↔ y ∈ normOneSubgroup k H))

/-- The two integrated operators, using pullback by the generator on the
upper quotient. -/
def SimilitudeTracePairIdentity
    (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    (σ : SimilitudeTwistNormalization k H iH τ)
    (f : C_c(AdelicGroupPoints k G, ℂ)) (φ : C_c(AdelicGroupPoints k H, ℂ)) : Prop :=
  operatorTrace ((similitudeIntegratedAction k H iH d' φ).comp
    (similitudeTwistAction k H iH σ)) =
  similitudeTraceComparisonScalar n l * operatorTrace (similitudeIntegratedAction k G iG d f)

/-- Comparison of the full-test trace actions on the compact positive-centre
quotients for tests matched at all places. -/
def SimilitudeStableBaseChangeTraceComparison : Prop :=
  SimilitudePositiveCentreNorm D ∧
  ∀ (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    (σ : SimilitudeTwistNormalization k H iH τ),
    SimilitudeDiagonalHaarComparison D d d' →
    ∀ (S : Finset (Langlands.Global.FinitePlace k))
      (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S)
      (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W)
      (a : SimilitudeGlobalArchimedeanCharts D),
      Nonempty (SimilitudeGlobalFiniteMatch D f φ) → SimilitudeArchimedeanMatch D a f φ →
      SimilitudeTracePairIdentity D d d' σ f.global φ.global

end Global

/-- The global statements used for any realization of the prescribed local datum. -/
def SimilitudeGlobalComparisonInputs : Prop :=
  ∀ (k M L B : Type) [Field k] [NumberField k] [IsTotallyReal k]
    [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
    [Field L] [NumberField L] [IsTotallyReal L] [Algebra k L] [FiniteDimensional k L]
    [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
    (n l : ℕ) (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l),
    SimilitudeStableBaseChangeGlobalTests D ∧ SimilitudeAdelicNormFibreCount D ∧
    SimilitudeStableBaseChangeGeometricComparison D ∧ SimilitudeStableBaseChangeTraceComparison D

section Local

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

/-- The hyperspecial elementary tests have common levels of bi-invariance.
The upper level is preserved by the cyclic generator. -/
def SimilitudeHyperspecialElementaryPairs
    (JF : CompactOpenLevel E.base.G) (JL : CompactOpenLevel E.upper.G)
    (hσ : Continuous E.action) : Prop :=
  JF.subgroup ≤ E.base.K.subgroup ∧ JL.subgroup ≤ E.upper.K.subgroup ∧
  JL.subgroup.map E.action.toMonoidHom = JL.subgroup ∧
  ∀ (p : SimilitudeElementaryParameter E), p.IsRegular →
    ∃ (hoF : IsOpen (elementarySupport E.base.K p.leviF p.base.t.val 1))
      (hoL : IsOpen (elementarySupport E.upper.K p.leviL p.upper.t.val E.action)),
      elementaryFunction p E.base.K hoF ∈ Hecke.TestFunction.biInvariant JF.subgroup JF.subgroup ∧
      twistedElementaryFunction p E.upper.K hσ hoL ∈
        Hecke.TestFunction.biInvariant JL.subgroup JL.subgroup ∧
      RegularStableMatching E (elementaryFunction p E.base.K hoF)
        (twistedElementaryFunction p E.upper.K hσ hoL)

/-- Use the Levi intersections of the hyperspecials in elementary matching
and smaller common levels for the finite spectral comparison. -/
def SimilitudeHyperspecialElementaryMatchingAtFixedLevels : Prop :=
  UnramifiedSimilitudeRegularElementaryMatching.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0} E →
  ∃ (JF : CompactOpenLevel E.base.G) (JL : CompactOpenLevel E.upper.G) (hσ : Continuous E.action),
    SimilitudeHyperspecialElementaryPairs E JF JL hσ

/-- The ordinary and cyclic local terms in a projected finite spectral sum. -/
structure SimilitudeFiniteTraceSpectrum where
  lowerCount : ℕ
  upperCount : ℕ
  lower : Fin lowerCount → Rep.{0} ℂ E.base.G
  upper : Fin upperCount → Rep.{0} ℂ E.UpperCyclicGroup
  lowerCoefficient : Fin lowerCount → ℂ
  upperCoefficient : Fin upperCount → ℂ
  lowerAdmissible : ∀ i, IsAdmissible (lower i).ρ
  upperAdmissible : ∀ j, IsAdmissible ((upper j).ρ.comp SemidirectProduct.inl)

/-- Repeated contributions from a local representation are grouped in its
coefficient. The generator is normalized on the upper hyperspecial fixed space. -/
def SimilitudeFiniteTraceSpectrum.IsNormalized
    {E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n}
    (t : SimilitudeFiniteTraceSpectrum E) : Prop :=
  let restricted (j : Fin t.upperCount) : Representation ℂ E.upper.G (t.upper j).V :=
    (t.upper j).ρ.comp SemidirectProduct.inl
  (∀ i, (t.lower i).ρ.IsIrreducible) ∧ (∀ j, (t.upper j).ρ.IsIrreducible) ∧
  Pairwise (fun i j => IsEmpty ((t.lower i).ρ.Equiv (t.lower j).ρ)) ∧
  Pairwise (fun i j => IsEmpty ((restricted i).Equiv (restricted j))) ∧
  ∀ j, (restricted j).IsIrreducible →
    ∀ x ∈ fixedVectors (restricted j) E.upper.K.subgroup,
      (t.upper j).ρ (SemidirectProduct.inr (cyclicGenerator E.degree)) x = x

/-- Replace the trace identity in one archimedean sector. The two functions
of the prescribed local test are the projected traces with all outside tests
fixed. Their finite expansions are required at the same levels for every
elementary and spherical test. -/
def SimilitudeFiniteSectorTraceReplacement
    (traceF : SchwartzBruhat E.base.G → ℂ) (traceL : SchwartzBruhat E.upper.G → ℂ)
    (c : ℂ) : Prop :=
  UnramifiedSimilitudeSphericalTraceReplacement.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} E →
  ∀ (JF : CompactOpenLevel E.base.G) (JL : CompactOpenLevel E.upper.G) (hσ : Continuous E.action),
    SimilitudeHyperspecialElementaryPairs E JF JL hσ →
    ∀ t : SimilitudeFiniteTraceSpectrum E, t.IsNormalized →
      (∀ f ∈ Hecke.TestFunction.biInvariant JF.subgroup JF.subgroup,
        traceF f = ∑ i, t.lowerCoefficient i *
          Character.distribution E.base.normalizedHaar (t.lower i).ρ (t.lowerAdmissible i) f) →
      (∀ φ ∈ Hecke.TestFunction.biInvariant JL.subgroup JL.subgroup,
        traceL φ = ∑ j, t.upperCoefficient j *
          twistedDistribution E.upper.normalizedHaar ((t.upper j).ρ.comp SemidirectProduct.inl)
            (t.upperAdmissible j) ((t.upper j).ρ (SemidirectProduct.inr (cyclicGenerator E.degree))) φ) →
      (∀ (p : SimilitudeElementaryParameter E), p.IsRegular →
        ∀ (hoF : IsOpen (elementarySupport E.base.K p.leviF p.base.t.val 1))
          (hoL : IsOpen (elementarySupport E.upper.K p.leviL p.upper.t.val E.action)),
          traceL (twistedElementaryFunction p E.upper.K hσ hoL) =
            c * traceF (elementaryFunction p E.base.K hoF)) →
      ∀ (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G), IsNormPair E f φ →
        traceL φ = c * traceF f

private def similitudeCentralizerId (x : E.base.G) :
    E.base.centralizer x ≃ₜ* twistedCentralizer (MonoidHom.id E.base.G) x := by
  rw [twistedCentralizer_id]

private abbrev ordinaryFibre (x : E.base.G) : Set E.base.G :=
  {y | E.base.IsStablyConjugate x y}

private abbrev twistedFibre (x : E.base.G) : Set E.upper.G :=
  {z | E.IsNormOf x z}

/-- The choices of representatives, reference Haar measure and geometric
conjugators quantified in `RegularStableMatching`. -/
structure SimilitudeRegularFibreChoices (x : E.base.G) where
  ordinary : ConjugacyRepresentatives (MonoidHom.id E.base.G) (ordinaryFibre E x)
  twisted : ConjugacyRepresentatives E.action.toMonoidHom (twistedFibre E x)
  reference : Measure (E.base.centralizer x)
  referenceHaar : reference.IsHaarMeasure
  ordinaryFrame (y : ordinaryFibre E x) :
    {h : E.base.H // MulAut.conj h (E.base.matrixUnit x) = E.base.matrixUnit y.val}
  twistedFrame (z : twistedFibre E x) :
    {h : E.upper.H // MulAut.conj h (E.upper.matrixUnit (E.baseChange x)) =
      E.upper.matrixUnit (E.norm z.val)}

/-- Compatible volume-one orbital measures with a single reference
centralizer Haar measure transported to the two regular fibres. -/
structure SimilitudeRegularFibreMeasures (x : E.base.G) (hx : E.base.IsRegularSemisimple x)
    (a : SimilitudeRegularFibreChoices E x) where
  ordinary :
    RegularOrbitalMeasures (MonoidHom.id E.base.G) E.base.normalizedHaar (ordinaryFibre E x)
  twisted :
    RegularOrbitalMeasures E.action.toMonoidHom E.upper.normalizedHaar (twistedFibre E x)
  ordinaryTransport (y : ordinaryFibre E x) :
    ordinary.centralizer y = Measure.map (((E.base.centralizerConj hx (a.ordinaryFrame y).val
      (a.ordinaryFrame y).property y.property.1).trans
      (similitudeCentralizerId E y.val)) : E.base.centralizer x → _) a.reference
  twistedTransport (z : twistedFibre E x) :
    twisted.centralizer z = Measure.map ((E.twistedCentralizerConj hx (a.twistedFrame z).val
      (a.twistedFrame z).property z.property.1) : E.base.centralizer x → _) a.reference

namespace SimilitudeRegularFibreMeasures

variable {E} {x : E.base.G} {hx : E.base.IsRegularSemisimple x}
  {a : SimilitudeRegularFibreChoices E x} (o : SimilitudeRegularFibreMeasures E x hx a)

/-- The two integrability conditions for the sums over the chosen representatives. -/
def HasIntegrableOrbits (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G) : Prop :=
  (∀ i, Integrable (twistedOrbitFunction (MonoidHom.id E.base.G) (a.ordinary.rep i : E.base.G) f)
    (o.ordinary.quotient (a.ordinary.rep i))) ∧
  (∀ i, Integrable (twistedOrbitFunction E.action.toMonoidHom (a.twisted.rep i : E.upper.G) φ)
    (o.twisted.quotient (a.twisted.rep i)))

/-- The ordinary stable sum in the ambient volume-one normalization. -/
def ordinarySum (f : SchwartzBruhat E.base.G) : ℂ :=
  a.ordinary.signedOrbitalIntegral o.ordinary (fun _ => 1) f

/-- The twisted stable sum in the ambient volume-one normalization. -/
def twistedSum (φ : SchwartzBruhat E.upper.G) : ℂ :=
  a.twisted.signedOrbitalIntegral o.twisted (fun _ => 1) φ

end SimilitudeRegularFibreMeasures

/-- Compatible quotient measures exist for every set of choices. Changing
representatives or conjugators preserves the sums at fixed reference Haar
measure, and rescaling that measure rescales both sums inversely. -/
def SimilitudeRegularFibreNormalization : Prop :=
  ∀ (x : E.base.G) (hx : E.base.IsRegularSemisimple x),
    (∀ a, Nonempty (SimilitudeRegularFibreMeasures E x hx a)) ∧
    ∀ (a b : SimilitudeRegularFibreChoices E x)
      (o : SimilitudeRegularFibreMeasures E x hx a) (o' : SimilitudeRegularFibreMeasures E x hx b)
      (q : ℝ≥0), 0 < q → b.reference = (q : ℝ≥0∞) • a.reference →
      ∀ (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G),
        (o.HasIntegrableOrbits f φ ↔ o'.HasIntegrableOrbits f φ) ∧
        o'.ordinarySum f = ((q : ℝ)⁻¹ : ℝ) • o.ordinarySum f ∧
        o'.twistedSum φ = ((q : ℝ)⁻¹ : ℝ) • o.twistedSum φ

/-- The local equality at regular elliptic norms for spherical pairs. -/
def SimilitudeEllipticNormMatching : Prop :=
  ∀ (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G), IsNormPair E f φ →
    ∀ (x : E.base.G) (hx : E.base.IsRegularSemisimple x), E.base.IsElliptic x →
      (∃ y, E.IsNormOf x y) →
      ∃ (a : SimilitudeRegularFibreChoices E x) (o : SimilitudeRegularFibreMeasures E x hx a),
        o.HasIntegrableOrbits f φ ∧ o.ordinarySum f = o.twistedSum φ

private abbrev leviOrdinaryFibre (P : StandardLeviShape E.base.unitary)
    (m : E.base.standardLevi P) : Set (E.base.standardLevi P) :=
  {y | E.base.multiplier m.val = E.base.multiplier y.val ∧
    ∃ h : E.base.H, (∀ w, MulEquiv.piUnits h w ∈ (P.blocks w).leviSubgroup (E.base.unitary.B w)) ∧
      MulAut.conj h (E.base.matrixUnit m.val) = E.base.matrixUnit y.val}

private abbrev leviTwistedFibre (P : StandardLeviShape E.base.unitary)
    (m : E.base.standardLevi P) : Set (E.upper.standardLevi (E.upperLeviShape P)) :=
  {z | E.IsLeviNormOf P m z}

/-- Inclusion of the two Levis gives bijections on rational classes in the
ordinary stable fibre and the twisted norm fibre of the regular parameter. -/
def SimilitudeRegularLeviFibreComparison (P : StandardLeviShape E.base.unitary)
    (m : E.base.standardLevi P) : Prop :=
  let MF := E.base.standardLevi P
  let XL := leviOrdinaryFibre E P m
  let YL := leviTwistedFibre E P m
  (∀ y : XL, E.base.IsStablyConjugate m.val y.val.val) ∧
  (∀ z : YL, E.IsNormOf m.val z.val.val) ∧
  (∀ y : ordinaryFibre E m.val, ∃ z : XL,
    IsTwistedConjugate ⊤ (MonoidHom.id E.base.G) z.val.val y.val) ∧
  (∀ y : twistedFibre E m.val, ∃ z : YL,
    IsTwistedConjugate ⊤ E.action.toMonoidHom z.val.val y.val) ∧
  (∀ y z : XL, IsTwistedConjugate ⊤ (MonoidHom.id E.base.G) y.val.val z.val.val ↔
    IsTwistedConjugate ⊤ (MonoidHom.id MF) y.val z.val) ∧
  (∀ y z : YL, IsTwistedConjugate ⊤ E.action.toMonoidHom y.val.val z.val.val ↔
    IsTwistedConjugate ⊤ (E.leviAction P) y.val z.val)

/-- A nonelliptic regular class is elliptic in a proper Levi chosen from
the split part of its centralizer, with both rational fibres inherited from that Levi. -/
def SimilitudeRegularLeviFibreReduction : Prop :=
  UnramifiedSimilitudeRegularClassDescription E →
  ∀ (x : E.base.G), E.base.IsRegularSemisimple x → ¬ E.base.IsElliptic x →
    ∃ (P : StandardLeviShape E.base.unitary) (m : E.base.standardLevi P) (g : E.base.G),
      E.base.standardLevi P ≠ ⊤ ∧ MulAut.conj g x = m.val ∧
      (∀ Q : StandardLeviShape E.base.unitary, E.base.standardLevi Q < E.base.standardLevi P →
        ∀ h : E.base.standardLevi P, MulAut.conj h.val m.val ∉ E.base.standardLevi Q) ∧
      SimilitudeRegularLeviFibreComparison E P m

/-- The normalized constant terms form a Levi norm pair. For representatives
coming from the Levi, inclusion transports the same centralizer measures.
Both ambient stable sums carry the same relative discriminant factor. -/
def SimilitudeRegularLeviSumDescent : Prop :=
  UnramifiedSimilitudeConstantTermDescent E →
  UnramifiedSimilitudeTwistedConstantTermDescent E →
  UnramifiedSimilitudeNormPairConstantTerm E →
  ∀ (P : StandardLeviShape E.base.unitary) (m : E.base.standardLevi P)
    (hm : E.base.IsRegularSemisimple m.val),
    SimilitudeRegularLeviFibreComparison E P m →
    ∀ (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G), IsNormPair E f φ →
      let PL := E.upperLeviShape P
      let MF := E.base.standardLevi P
      let ML := E.upper.standardLevi PL
      let XL := leviOrdinaryFibre E P m
      let YL := leviTwistedFibre E P m
      ∃ (fP : SchwartzBruhat MF) (φP : SchwartzBruhat ML),
        (fP : MF → ℂ) = E.base.normalizedConstantTerm P (MonoidHom.id E.base.G) f ∧
        (φP : ML → ℂ) = E.upper.normalizedConstantTerm PL E.action.toMonoidHom φ ∧
        IsLeviNormPair E P fP φP ∧
        ∀ (haar : Measure (E.base.centralizer m.val)), haar.IsHaarMeasure →
          ∃ (a : SimilitudeRegularFibreChoices E m.val)
            (o : SimilitudeRegularFibreMeasures E m.val hm a)
            (rF : ConjugacyRepresentatives (MonoidHom.id MF) XL)
            (rL : ConjugacyRepresentatives (E.leviAction P) YL)
            (oF : RegularOrbitalMeasures (MonoidHom.id MF) (E.base.leviHaar P) XL)
            (oL : RegularOrbitalMeasures (E.leviAction P) (E.upper.leviHaar PL) YL)
            (eF : Fin rF.count ≃ Fin a.ordinary.count) (eL : Fin rL.count ≃ Fin a.twisted.count),
            a.reference = haar ∧
            (∀ i, (a.ordinary.rep (eF i)).val = (rF.rep i).val.val ∧
              (oF.centralizer (rF.rep i)).map (fun z => z.val.val) =
                (o.ordinary.centralizer (a.ordinary.rep (eF i))).map Subtype.val) ∧
            (∀ i, (a.twisted.rep (eL i)).val = (rL.rep i).val.val ∧
              (oL.centralizer (rL.rep i)).map (fun z => z.val.val) =
                (o.twisted.centralizer (a.twisted.rep (eL i))).map Subtype.val) ∧
            o.HasIntegrableOrbits f φ ∧
            (∀ i, Integrable (twistedOrbitFunction (MonoidHom.id MF) (rF.rep i : MF) fP)
              (oF.quotient (rF.rep i))) ∧
            (∀ i, Integrable (twistedOrbitFunction (E.leviAction P) (rL.rep i : ML) φP)
              (oL.quotient (rL.rep i))) ∧
            let factor := (Real.sqrt (E.base.relativeDiscriminantAbs P m))⁻¹
            o.ordinarySum f = factor • rF.signedOrbitalIntegral oF (fun _ => 1) fP ∧
            o.twistedSum φ = factor • rL.signedOrbitalIntegral oL (fun _ => 1) φP

/-- The class, norm, vanishing and normalized constant-term inputs to regular descent. -/
def SimilitudeRegularDescentInputs : Prop :=
  UnramifiedSimilitudeRegularClassDescription E ∧
  UnramifiedSimilitudeEllipticNormCriterion E ∧
  UnramifiedSimilitudeRegularNonNormVanishing E ∧
  UnramifiedSimilitudeConstantTermDescent E ∧
  UnramifiedSimilitudeTwistedConstantTermDescent E ∧
  UnramifiedSimilitudeNormPairConstantTerm E

/-- With the regular class and descent inputs, the elliptic identities in
all ranks give the full regular identity by induction through proper Levis. -/
def SimilitudeRegularSphericalDescent : Prop :=
  (∀ (n : ℕ) [NeZero n] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n),
    IsField E.base.M → SimilitudeRegularDescentInputs E) →
  (∀ (n : ℕ) [NeZero n] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n),
    IsField E.base.M → SimilitudeEllipticNormMatching E) →
  ∀ (n : ℕ) [NeZero n] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n),
    IsField E.base.M →
    ∀ (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G),
      IsNormPair E f φ → RegularStableMatching E f φ

/-- Realization and the compact trace comparison reduce the local
fundamental lemma in the field-coefficient case to the regular unit identity,
hyperspecial elementary matching, finite trace replacement and regular descent. -/
def UnramifiedSimilitudeRegularFundamentalLemmaOfGlobalComparison : Prop :=
  (∀ (Q A : Type) [Field Q] [Algebra F Q] [CommRing A] [Algebra F A],
    SimilitudeStableBaseChangeGlobalRealization (F := F) (Q := Q) (E := A)) →
  SimilitudeGlobalComparisonInputs →
  (∀ (n : ℕ) [NeZero n],
    UnramifiedSimilitudeRegularUnitFundamentalLemma.{0, 0, 0, 0, 0, 0, 0} (F := F) (n := n)) →
  (∀ (n : ℕ) [NeZero n] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n),
    IsField E.base.M →
    UnramifiedSimilitudeRegularElementaryMatching.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0} E ∧
    UnramifiedSimilitudeSphericalTraceReplacement.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} E ∧
    SimilitudeRegularDescentInputs E) →
  ∀ (n : ℕ) [NeZero n] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n),
    IsField E.base.M →
    ∀ (f : SchwartzBruhat E.base.G) (φ : SchwartzBruhat E.upper.G),
      IsNormPair E f φ → RegularStableMatching E f φ

end Local

end Langlands.BaseChange.Unitary
