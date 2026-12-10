import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Shimura.PEL.HarrisKottwitzRegularCentralizerMeasures
import Langlands.Shimura.PEL.HarrisKottwitzRegularReferenceMeasures
import Langlands.Shimura.PEL.HarrisKottwitzRegularNormCentralizer
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparison

/-! # Orbital measures for regular Harris triples -/

noncomputable section

open NumberField MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzDual
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicMeasurableSpace
  finiteAdelicBorelSpace localPointsMeasurableSpace localPointsBorelSpace
  primeToPointsMeasurableSpace primeToPointsBorelSpace

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H :=
  Subtype.borelSpace _

private theorem exists_singletonOrbitalMeasures {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (twist : G →* G) (htwist : Continuous twist)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (x : G) (η : Measure (twistedCentralizer twist x)) [η.IsHaarMeasure]
    [η.IsMulRightInvariant] :
    ∃ O : RegularOrbitalMeasures twist μ {x}, O.centralizer ⟨x, Set.mem_singleton _⟩ = η := by
  let η' (y : ({x} : Set G)) : Measure (twistedCentralizer twist y.val) :=
    (Set.mem_singleton_iff.mp y.property).symm ▸ η
  have hHaar (y : ({x} : Set G)) : (η' y).IsHaarMeasure := by
    rcases y with ⟨y, hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact inferInstanceAs η.IsHaarMeasure
  have hRight (y : ({x} : Set G)) : (η' y).IsMulRightInvariant := by
    rcases y with ⟨y, hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact inferInstanceAs η.IsMulRightInvariant
  have hquot (y : ({x} : Set G)) :
      let _ := hRight y
      CompatibleMeasureExists (twistedCentralizer twist y.val) μ (η' y) := by
    have hclosed := isClosed_twistedCentralizer_of_continuous twist htwist y.val
    let := hclosed.locallyCompactSpace
    let : SecondCountableTopology (twistedCentralizer twist y.val) :=
      IsEmbedding.subtypeVal.secondCountableTopology
    let := hHaar y
    let := hRight y
    exact compatibleMeasureExists _ hclosed μ (η' y)
  let O : RegularOrbitalMeasures twist μ {x} :=
    { centralizer := η'
      quotient := fun y => (hquot y).choose
      haar := hHaar
      rightInvariant := hRight
      compatible := fun y => (hquot y).choose_spec }
  exact ⟨O, rfl⟩

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}

local notation "σ" => D.rationalInvolution
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ
local notation "B" γ:max => (σ).similitudeCentralizerAlgebra γ
local notation "Gaway" => (σ).PrimeToPoints p

/-- An away adelic centralizer identification is geometric if it is induced
at each completion by a conjugation from the rational to the away entry. -/
def HasRegularAwayCentralizerEquiv {M : Type} [Field M] [Algebra ℚ M]
    (t : KottwitzTriple D p M) : Prop :=
  ∃ e : (τ t.rational).PrimeToPoints p ≃ₜ* twistedCentralizer (MonoidHom.id Gaway) t.away,
    ∀ v : PrimeToFinitePlace p,
      let geom := (σ).pointsMap (IsScalarTower.toAlgHom ℚ (FiniteCompletion ℚ v.1)
        (AlgebraicClosure (FiniteCompletion ℚ v.1)))
      ∃ g : (σ).Points (AlgebraicClosure (FiniteCompletion ℚ v.1)),
        g * (σ).diagonalPoints _ t.rational * g⁻¹ =
          geom (DefiniteForms.primeToLocalMap σ p v t.away) ∧
        ∀ x : (τ t.rational).PrimeToPoints p,
          geom (DefiniteForms.primeToLocalMap σ p v (e x).val) =
            g * geom (((σ).similitudeCentralizerPointsEquiv t.rational
              (FiniteCompletion ℚ v.1) (DefiniteForms.primeToLocalMap (τ t.rational) p v x)).val) *
              g⁻¹

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem regularCentralizerHaar_rightInvariant (hdiv : D.IsDivision)
    {γ : (σ).similitudes} (hγ : IsRegularRational D γ)
    (S : Type) [CommRing S] [Algebra ℚ S] [TopologicalSpace S]
    (μ : Measure ((τ γ).Points S)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  let : CommRing (B γ) :=
    { toRing := inferInstance
      mul_comm := regularCentralizer_mul_comm D hdiv hγ }
  have hcomm (x y : ((τ γ).baseChange S).similitudes) : x * y = y * x := by
    apply Subtype.ext
    apply Prod.ext
    · change x.val.1 * y.val.1 = y.val.1 * x.val.1
      exact Units.ext (mul_comm (x.val.1 : S ⊗[ℚ] B γ) (y.val.1 : S ⊗[ℚ] B γ))
    · change x.val.2 * y.val.2 = y.val.2 * x.val.2
      exact mul_comm x.val.2 y.val.2
  refine ⟨fun g => ?_⟩
  have heq : (fun x : (τ γ).Points S => x * g) = (fun x => g * x) :=
    funext fun x => hcomm x g
  rw [heq, map_mul_left_eq_self]

private local instance secondCountable_primeToPoints {A' : Type} [Ring A'] [Algebra ℚ A']
    [Module.Finite ℚ A'] (s : AlgebraInvolution ℚ A') :
    SecondCountableTopology (s.PrimeToPoints p) := by
  let := finiteAdeles_secondCountableTopology ℚ
  let := points_secondCountableTopology s (FiniteAdeles ℚ)
  exact ((localSplit p s).symm.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkRight (1 : s.Points (BaseField p)))).secondCountableTopology

variable [IsCMField K] {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀))
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j)

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

include C in
/-- Chosen finite centralizer Haar factors give the two compatible orbital
measures and the counting covolume of an elliptic regular triple. -/
theorem exists_regularTripleOrbitalData (hdiv : D.IsDivision)
    (t : KottwitzTriple D p T.extension.field.Carrier)
    (hreg : IsRegularRational D t.rational) (haway : HasRegularAwayCentralizerEquiv t)
    (hnorm : t.HasMatchingNorm (T.extension.frobenius.restrictScalars ℚ)
      (localDegree p θ nfun * j) (T.extension.embedding.restrictScalars ℚ))
    [CompactSpace (τ t.rational).realSlice]
    (ηp : Measure ((τ t.rational).Points (BaseField p))) [ηp.IsHaarMeasure]
    (ηaway : Measure ((τ t.rational).PrimeToPoints p)) [ηaway.IsHaarMeasure]
    (μaway : Measure Gaway) [μaway.IsHaarMeasure] [μaway.IsMulRightInvariant] :
    letI := T.extension.localData.topology
    ∀ (μext : Measure T.ExtensionPoints) [μext.IsHaarMeasure] [μext.IsMulRightInvariant],
      ∃ I : RegularTripleOrbitalData T t μaway μext,
        ηp = I.finite.atP ∧ ηaway = I.finite.away := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  intro μext _ _
  let s := τ t.rational
  let : IsSimpleRing A := D.simple
  let := t2Space_primeToFiniteAdeles p
  let := locallyCompactSpace_primeToFiniteAdeles p
  let := (σ).points_t2Space (PrimeToFiniteAdeles p)
  let := (σ).points_locallyCompactSpace (PrimeToFiniteAdeles p)
  let := baseField_locallyCompactSpace p
  let := s.points_t2Space (BaseField p)
  let := s.points_t2Space (PrimeToFiniteAdeles p)
  let := s.points_locallyCompactSpace (BaseField p)
  let := s.points_locallyCompactSpace (PrimeToFiniteAdeles p)
  let := finiteAdeles_secondCountableTopology ℚ
  let := points_secondCountableTopology s (FiniteAdeles ℚ)
  let : SecondCountableTopology (s.Points (BaseField p)) :=
    ((localSplit p s).symm.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkLeft (1 : s.PrimeToPoints p))).secondCountableTopology
  let := T.extension.localData.fieldT2
  let := extension_isTopologicalRing T
  let : LocallyCompactSpace T.extension.field.Carrier :=
    T.extension.localData.localField.toLocallyCompactSpace
  let := T.extension.localData.moduleTopology
  let : SecondCountableTopology T.extension.field.Carrier :=
    secondCountable_of_isModuleTopology (Padic p) T.extension.field.Carrier
  let := (σ).points_t2Space T.extension.field.Carrier
  let := (σ).points_locallyCompactSpace T.extension.field.Carrier
  let := points_secondCountableTopology σ T.extension.field.Carrier
  obtain ⟨eaway, heaway⟩ := haway
  obtain ⟨ep, hep⟩ := exists_regularNormTwistedCentralizerEquiv T hdiv t hreg hnorm
  let : ηp.IsMulRightInvariant := regularCentralizerHaar_rightInvariant hdiv hreg _ ηp
  let : ηaway.IsMulRightInvariant := regularCentralizerHaar_rightInvariant hdiv hreg _ ηaway
  let : (ηp.map ep).IsMulRightInvariant := isMulRightInvariant_map ep ηp
  let : (ηaway.map eaway).IsMulRightInvariant := isMulRightInvariant_map eaway ηaway
  obtain ⟨Oaway, hOaway⟩ := exists_singletonOrbitalMeasures (MonoidHom.id Gaway)
    continuous_id μaway t.away (ηaway.map eaway)
  obtain ⟨Op, hOp⟩ := exists_singletonOrbitalMeasures T.twist (continuous_twist T) μext
    t.delta (ηp.map ep)
  let F : FiniteCentralizerHaar s p :=
    ⟨ηp, ηaway, (localSplit p s).symm.isHaarMeasure_map (ηp.prod ηaway)⟩
  let : F.product.IsHaarMeasure := F.haar
  let : CompactSpace (LeftQuotient s.rationalSliceSubgroup) :=
    compactSpace_centralizerRationalSliceQuotient D C hdiv t.rational
  obtain ⟨Q⟩ := nonempty_finiteCentralizerQuotient_of_compactSlice s F.product
  refine ⟨⟨Oaway, Op, eaway, heaway, ep, hep, F, ?_, ?_, Q⟩, rfl, rfl⟩
  · change ηp = (Op.centralizer ⟨t.delta, Set.mem_singleton _⟩).map ep.symm
    rw [hOp, Measure.map_map (f := ep) (g := ep.symm)
      ep.symm.continuous.measurable ep.continuous.measurable,
      show (ep.symm : _ → _) ∘ ep = id from funext ep.symm_apply_apply, Measure.map_id]
  · change ηaway = (Oaway.centralizer ⟨t.away, Set.mem_singleton _⟩).map eaway.symm
    rw [hOaway, Measure.map_map (f := eaway) (g := eaway.symm)
      eaway.symm.continuous.measurable eaway.continuous.measurable,
      show (eaway.symm : _ → _) ∘ eaway = id from funext eaway.symm_apply_apply, Measure.map_id]

/-- The orbital measures of all regular elliptic triples can be chosen by
transporting the finite Haar factors of their rational stable classes. -/
theorem exists_regularTripleOrbitalFamily (T' : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)
    (hdiv : D.IsDivision)
    (hcompact : ∀ γ : (σ).similitudes, IsRegularRational D γ → IsElliptic D γ →
      CompactSpace (τ γ).realSlice)
    (haway : ∀ t : KottwitzTriple D p T'.extension.field.Carrier,
      IsRegularRational D t.rational → t.HasMatchingAwayComponents →
        HasRegularAwayCentralizerEquiv t)
    (M : ∀ a : RegularRationalStableClass D, RegularStableCentralizerMeasures D a p)
    (hM : ∀ a, (M a).finite.atP.IsHaarMeasure ∧ (M a).finite.away.IsHaarMeasure)
    (μaway : Measure Gaway) [μaway.IsHaarMeasure] [μaway.IsMulRightInvariant] :
    letI := T'.extension.localData.topology
    ∀ (μext : Measure T'.ExtensionPoints) [μext.IsHaarMeasure] [μext.IsMulRightInvariant],
      let Index := frobeniusRegularEllipticClasses T'
      let rep := fun t : Index => tripleRepresentative D C T' t.val
      ∃ I : ∀ t : Index, RegularTripleOrbitalData T' (rep t) μaway μext,
        ∀ t : Index, ∃ a : RegularRationalStableClass D,
          (σ).IsGeometricallyConjugate a.representative.val (rep t).rational ∧
          ∃ e : RegularCentralizerTransport D (M a).reference (rep t).rational,
            (M a).finite.atP.map (e.pointsContinuousEquiv (BaseField p)) = (I t).finite.atP ∧
            (M a).finite.away.map (e.pointsContinuousEquiv (PrimeToFiniteAdeles p)) =
              (I t).finite.away := by
  classical
  let := T'.extension.localData.topology
  intro μext _ _
  dsimp only
  have hdata (i : frobeniusRegularEllipticClasses T') :
      let t := tripleRepresentative D C T' i.val
      ∃ I : RegularTripleOrbitalData T' t μaway μext,
        ∃ a : RegularRationalStableClass D,
          (σ).IsGeometricallyConjugate a.representative.val t.rational ∧
          ∃ e : RegularCentralizerTransport D (M a).reference t.rational,
            (M a).finite.atP.map (e.pointsContinuousEquiv (BaseField p)) = I.finite.atP ∧
            (M a).finite.away.map (e.pointsContinuousEquiv (PrimeToFiniteAdeles p)) =
              I.finite.away := by
    let t := tripleRepresentative D C T' i.val
    have ht := i.val.out.property
    have hreg : IsRegularRational D t.rational := i.property
    let : CompactSpace (τ t.rational).realSlice := hcompact t.rational hreg ht.1
    obtain ⟨a, ha⟩ := exists_regularRationalStableClass D hreg
    obtain ⟨e⟩ := nonempty_regularCentralizerTransport D hdiv
      ((M a).sameClass.symm.trans ha)
      (isRegularRational_of_geometricConjugacy D hdiv (M a).sameClass a.representative.property)
    let := (hM a).1
    let := (hM a).2
    let ep := e.pointsContinuousEquiv (BaseField p)
    let eaway := e.pointsContinuousEquiv (PrimeToFiniteAdeles p)
    let ηp := (M a).finite.atP.map ep
    let ηaway := (M a).finite.away.map eaway
    let : ηp.IsHaarMeasure := ep.isHaarMeasure_map _
    let : ηaway.IsHaarMeasure := eaway.isHaarMeasure_map _
    obtain ⟨I, hIp, hIaway⟩ := exists_regularTripleOrbitalData C T' hdiv t hreg
      (haway t hreg ht.2.1) ht.2.2 ηp ηaway μaway μext
    exact ⟨I, a, ha, e, hIp, hIaway⟩
  exact ⟨fun i => (hdata i).choose, fun i => (hdata i).choose_spec⟩

end Langlands.Shimura.KottwitzGlobal
