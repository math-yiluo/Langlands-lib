import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceWavePacketFourier
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInvariantConstantTerm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardLeviWavePacketFourier
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardComparisonHaar
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierAnalyticAtProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSplitCenterSourceHaar
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSplitCenterSourceCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketConstantTermProof

/-! # Waldspurger VII.2.1 for invariant families at the source compact -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison Association

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu

variable (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

/-- Under the source normalization of the quotient Haar measures, the normalization in every
Weyl comparison has the split centre and the quotient measure of the index. -/
theorem leviNormalizationMatches_of_intrinsic
    (hn : SourceMeasure.IntrinsicQuotientNormalization a mu d) (t : Theta) :
    LeviNormalizationMatches hG a ha mu C.presentation t (C.normalization t) :=
  ⟨SourceMeasure.comparisonCenter_map C t, SourceMeasure.comparisonQuotientHaar_map C t hn⟩

/-- The target of a compact Weyl lift from `t` to its own parabolic is the index `(P, O)`
exactly when the class of the lift transports the orbit of `t` to `O`. -/
theorem target_eq_iff_quotientWeylTransports (t : Theta)
    (O : OrbitClass (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1)) (n : C.Lift t t.1) :
    C.target t t.1 n = ⟨t.1, O⟩ ↔
      quotientWeylTransports a ha mu t ⟨t.1, O⟩ (C.centralizer_le t.1)
        (conjugacyQuotientToTransporter a ha mu t ⟨t.1, O⟩ (C.centralizer_le t.1)
          (liftClass (d t.1) (C.centralizer_le t.1) n)) := by
  change _ ↔ WeylTransports a ha mu (weylElement (C.centralizer_le t.1) (d t.1).compact n).val
    t ⟨t.1, O⟩
  constructor
  · intro h
    rw [← h]
    exact C.target_transports t t.1 n
  · intro h
    exact (C.target_transports t t.1 n).eq_of_same_parabolic h (C.centralizer_le t.1) rfl

/-- The orbit class, at the Levi of `q`, of the target of a compact Weyl lift `n` from `t` to
the parabolic `q`. -/
def targetOrbit (t : Theta) (q : SemistandardSpectralIndex i) (n : C.Lift t q) :
    OrbitClass (chosenLeviModel q) (a q) (ha q) (mu q) :=
  (C.target t q n).2

/-- The target of a compact Weyl lift to `q` is the index `(q, targetOrbit)`. -/
theorem target_eq_mk_targetOrbit (t : Theta) (q : SemistandardSpectralIndex i) (n : C.Lift t q) :
    C.target t q n = ⟨q, targetOrbit C t q n⟩ :=
  rfl

open Classical in
/-- **Counting the Weyl classes.** For a system of compact lifts of the classes of
`W(G|M)` with `M` the Levi of `t`, the number of classes whose lift has target orbit `O` is the
number of classes `s` with `s O_t = O`. -/
theorem sum_ite_targetOrbit_eq_orbitWeylSum [Finite (relativeWeylGroup i)] (t : Theta)
    (O : OrbitClass (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1))
    (lift : SemistandardWeylConjugacyQuotient i t.1.toLevi t.1.toLevi (C.centralizer_le t.1) →
      C.Lift t t.1)
    (hlift : ∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w)
    {A : Type*} [AddCommMonoid A] (x : A) :
    (∑ w ∈ @Finset.univ _ (Fintype.ofFinite
        (SemistandardWeylConjugacyQuotient i t.1.toLevi t.1.toLevi (C.centralizer_le t.1))),
      if targetOrbit C t t.1 (lift w) = O then x else 0) =
      orbitWeylSum a ha mu t ⟨t.1, O⟩ (C.centralizer_le t.1) (fun _ => x) := by
  let := Fintype.ofFinite
    (SemistandardWeylConjugacyQuotient i t.1.toLevi t.1.toLevi (C.centralizer_le t.1))
  let := Fintype.ofFinite (OrbitWeylTransporters a ha mu t ⟨t.1, O⟩ (C.centralizer_le t.1))
  have hiff : ∀ w, targetOrbit C t t.1 (lift w) = O ↔
      quotientWeylTransports a ha mu t ⟨t.1, O⟩ (C.centralizer_le t.1)
        (conjugacyQuotientToTransporter a ha mu t ⟨t.1, O⟩ (C.centralizer_le t.1) w) := by
    intro w
    have h := target_eq_iff_quotientWeylTransports C t O (lift w)
    rw [hlift w, target_eq_mk_targetOrbit] at h
    refine Iff.trans ?_ h
    constructor
    · intro h
      rw [h]
    · intro h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  unfold orbitWeylSum
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
    Finset.card_univ]
  congr 1
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight hiff)

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
/-- A Weyl orbit sum of a constant term is a multiple of the term. -/
theorem orbitWeylSum_const [Finite (relativeWeylGroup i)] (t t' : Theta)
    (hM : torusCentralizer i ≤ t.1.levi) {A : Type*} [AddCommMonoid A] (x : A) :
    orbitWeylSum a ha mu t t' hM (fun _ => x) =
      Nat.card (OrbitWeylTransporters a ha mu t t' hM) • x := by
  unfold orbitWeylSum
  let := Fintype.ofFinite (OrbitWeylTransporters a ha mu t t' hM)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card]

/-- Two vectors of a product-induced coefficient representation with the same values at every
pair of arguments are equal. -/
theorem productInducedCoefficientObject_ext {p : SemistandardSpectralIndex i}
    {A : SmoothRep.{0, u, uV} ℂ (levi p)}
    {v w : productInducedCoefficientObject (decomposition p) (isClosed_radical p) A}
    (h : ∀ x, semistandardCoefficientEval v x = semistandardCoefficientEval w x) : v = w :=
  Subtype.ext (Subtype.ext (funext h))

/-- Evaluation of a product-induced coefficient vector at a pair of arguments is homogeneous. -/
theorem semistandardCoefficientEval_smul {p : SemistandardSpectralIndex i}
    {A : SmoothRep.{0, u, uV} ℂ (levi p)} (c : ℂ)
    (v : productInducedCoefficientObject (decomposition p) (isClosed_radical p) A)
    (x : rationalPoints G × rationalPoints G) :
    semistandardCoefficientEval (c • v) x = c • semistandardCoefficientEval v x :=
  rfl

/-- Evaluation of a product-induced coefficient vector commutes with natural multiples. -/
theorem semistandardCoefficientEval_nsmul {p : SemistandardSpectralIndex i}
    {A : SmoothRep.{0, u, uV} ℂ (levi p)} (k : ℕ)
    (v : productInducedCoefficientObject (decomposition p) (isClosed_radical p) A)
    (x : rationalPoints G × rationalPoints G) :
    semistandardCoefficientEval (k • v) x = k • semistandardCoefficientEval v x := by
  rw [← Nat.cast_smul_eq_nsmul ℂ k v, semistandardCoefficientEval_smul, Nat.cast_smul_eq_nsmul]

/-- The component at the index `(p, O)` of a smooth family, as a smooth coherent section of the
orbit `O` of the Levi of `p`. -/
def componentAt (f : rationalSemistandardThetaSmoothSections.{u, uV} a ha mu d)
    (p : SemistandardSpectralIndex i)
    (O : OrbitClass.{u, uV} (chosenLeviModel p) (a p) (ha p) (mu p)) :
    smoothOrbitSections.{u, uV} (chosenLeviModel p) (d p)
      (orbitRepresentative.{u, uV} (chosenLeviModel p) (a p) (ha p) (mu p) O) :=
  ⟨f.val ⟨p, O⟩, by
    have h := f.property.1 ⟨p, O⟩
    unfold rationalSemistandardThetaComponentSpace at h
    exact h⟩

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
/-- The value of the component at `(p, O)` is the value of the family there. -/
theorem componentAt_val (f : rationalSemistandardThetaSmoothSections.{u, uV} a ha mu d)
    (p : SemistandardSpectralIndex i)
    (O : OrbitClass.{u, uV} (chosenLeviModel p) (a p) (ha p) (mu p)) :
    (componentAt f p O).val = f.val ⟨p, O⟩ :=
  rfl

variable [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]

/-- **The comparison integrals of an invariant family on the Levi.** For a compact Weyl lift `n`
from `t` to its own parabolic, the orbit integral of the comparison terms of the component at `t`
of an invariant family `ψ` is the integral, over the target orbit `O_n` of the Levi `M` of `t`
with its normalized orbit measure, of the Levi coefficients of the component of `ψ` at
`(P, O_n)`. -/
theorem integral_constantTermWeylOrbit_eq_targetOrbit
    (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
    (ψ : rationalSemistandardThetaInvariantSections C) (t : Theta) (n : C.Lift t t.1)
    (g : rationalPoints G × rationalPoints G) (m : levi t.1) :
    ∫ ω, constantTermWeylOrbit C n (rationalSemistandardThetaComponent a ha mu d t ψ.val) ω g m
        ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t =
      ∫ ω, unitaryOrbitLeviCoefficient (decomposition t.1) (isClosed_radical t.1)
          (chosenLeviModel t.1).normCharacters
          (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1)
            (targetOrbit C t t.1 n))
          ((chosenLeviModel t.1).splitCenter (a t.1))
          ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
          (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1)
            (targetOrbit C t t.1 n))
          (componentAt ψ.val t.1 (targetOrbit C t t.1 n)).val ω g m
        ∂SourceMeasure.normalizedOrbitMeasure (chosenLeviModel t.1) (a t.1) (ha t.1) (hindex t.1)
          (mu t.1) (SourceMeasure.orbitClassBase (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1)
            (targetOrbit C t t.1 n)) :=
  (integral_constantTermWeylOrbit_eq C n hindex
    (rationalSemistandardThetaComponent a ha mu d t ψ.val)
    (rationalSemistandardThetaComponent a ha mu d (C.target t t.1 n) ψ.val)
    (fun A => ψ.property t t.1 n A) g m).2

set_option maxHeartbeats 4000000 in
/-- **Proposition VII.2.1 for invariant families, from VI.4.1(ii).** Assume the common-Levi
constant-term formula VI.4.1(ii) for the comparison data `C`, and that every element of the
split centre `A_M` of a Levi `M` lying in the kernel `M¹` of the norm characters lies in `K`.
Then, at the source compact `K`, the Fourier family of the Schwartz packet of the component at
`t = (P, O_t)` of a `C`-invariant family `ψ`, read at `(P, O)`, is `γ(G|M) c(G|M)²` times the
sum over the classes `s ∈ W(G|M)` with `s O_t = O` of `ψ` at `(P, O)`. -/
theorem fourierFamily_schwartzPacket_eq_orbitWeylSum [∀ p, (mu p).IsInvInvariant]
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
    (hspecial : WeakExpansion.IsSpecialVertexCompact ν hi K)
    {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)) (hρ : IsClosedSubgroup ρ)
    (hd : ∀ p, (d p).compact = K)
    (hmu : ∀ p, mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK)
    (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
    (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1)
      (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2))
    (hQ : ∀ t, (Q t).compact = K)
    (hmem : ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ)
    (hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
      (rationalXi hK hPK) (rationalHeight (F := F) ρ))
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
    (hT : ∀ (p : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
        ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
      HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) ρ)
        ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
          A.obj).representation)
    (ψ : rationalSemistandardThetaInvariantSections C) (t : Theta)
    (O : OrbitClass (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1))
    (h41 : CommonLeviConstantTermStatement C hindex Q hK hPK ρ hi)
    (hmass : ∀ (p : SemistandardSpectralIndex i) (c : levi p),
      c ∈ (chosenLeviModel p).splitCenter (a p) →
      c ∈ commonNormKernel (chosenLeviModel p).normCharacters → (c : rationalPoints G) ∈ K) :
    letI := hG.finite_relativeWeylGroup i hi
    (letI := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK;
      rationalSemistandardFourierFamily hG hi hν hK hPK ρ hsw a ha mu d hdelta hT
        (schwartzPacket hG a ha mu d C.presentation hindex Q hK hPK ρ hmem t
          (rationalSemistandardThetaComponent a ha mu d t ψ.val)) ⟨t.1, O⟩) =
      (sourceWeylScale hG C.presentation hK t.1 : ℂ) •
        orbitWeylSum a ha mu t ⟨t.1, O⟩ (C.centralizer_le t.1) (fun _ => ψ.val.val ⟨t.1, O⟩) := by
  have := hG.finite_relativeWeylGroup i hi
  have := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK
  -- the source normalizations
  obtain ⟨_, _, _, _, x0, _, hprop, heq⟩ := id hspecial
  have hSpecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i ν K.toSubgroup :=
    heq ▸ hprop
  have hn : SourceMeasure.IntrinsicQuotientNormalization a mu d := fun p => by
    rw [hd p, hmu p]
    exact (chosenLeviModel p).sourceQuotientHaar_normalized (a p) K hK
  have hhaar : ∀ p, SourceLeviQuotientHaar a mu (K := K) p := fun p => by
    unfold SourceLeviQuotientHaar
    rw [hmu p]
    exact (chosenLeviModel p).sourceQuotientHaar_normalized (a p) K hK
  have hsource : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) :=
    ⟨hSpecial, hd, hQ⟩
  have hmatch := leviNormalizationMatches_of_intrinsic C hn t
  choose lift hlift using liftClass_surjective (q := t.1) (d t.1) (C.centralizer_le t.1)
    (C.hasWeylRepresentatives t.1)
  have hVI := h41 hν hρ hspecial hsource hhaar hmem t
    (rationalSemistandardThetaComponent a ha mu d t ψ.val) t.1 rfl hmatch lift hlift
  -- the analytic inputs of VII.1.2 on the Levi of `t`
  have hsq := orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1)
    (mu t.1) O
  obtain ⟨ΞL, hin⟩ := fourierAnalyticAt hK hPK ρ (chosenLeviModel t.1) (d t.1)
    (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) O)
    ((chosenLeviModel t.1).splitCenter (a t.1))
    ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
    hG hi hν hSpecial hρ (hd t.1) hsq
  have : Nonempty (CompactOpenSubgroup (levi t.1)) := by
    obtain ⟨L, hLc, _⟩ := compactOpenCofinal t.1 (d t.1) ⊤
    exact ⟨⟨L, hLc⟩⟩
  let := hin.levi_left
  let := hin.levi_right
  let := hin.levi_inv
  -- the source measures on the split centre and the quotient
  let : MeasurableSpace
      (QuotientIntegration.LeftQuotient ((chosenLeviModel t.1).splitCenter (a t.1))) := borel _
  have : BorelSpace
      (QuotientIntegration.LeftQuotient ((chosenLeviModel t.1).splitCenter (a t.1))) := ⟨rfl⟩
  obtain ⟨nuQ, hνc, hνμ⟩ := SourceMeasure.exists_isCompatible_splitCenterSourceHaar
    (chosenLeviModel t.1) (a t.1) (ha t.1) K hK
  have hνμ' := hνμ.trans (hmu t.1).symm
  have hmass1 := SourceMeasure.splitCenterSourceHaar_normKernel (chosenLeviModel t.1) (a t.1)
    (ha t.1) K hK (hmass t.1)
  have hfin : SourceMeasure.splitCenterSourceHaar (chosenLeviModel t.1) (a t.1) (ha t.1) K hK
      (Subtype.val ⁻¹' (commonNormKernel (chosenLeviModel t.1).normCharacters :
        Set (levi t.1))) < ⊤ := by
    rw [hmass1]
    exact ENNReal.one_lt_top
  funext A
  apply productInducedCoefficientObject_ext
  intro x
  refine (rationalSemistandardFourierOrbit_eval_constantTerm hG hi hν hK hPK ρ hsw t.1
    (chosenLeviModel t.1) (d t.1) (hdelta t.1)
    (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) O)
    ((chosenLeviModel t.1).splitCenter (a t.1))
    ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) hsq
    (fun A => hT t.1 A.val (unitaryOrbitRepresentative_isDiscreteSeries _ _ _ _ _ hsq A))
    _ _ _ _ hin _ A x).trans ?_
  have : Nonempty (CompactOpenSubgroup (rationalPoints G)) :=
    ⟨Langlands.BruhatTits.rationalPointCompactOpenSubgroup F G⟩
  have h5b := SourceMeasure.coefficientFourierTransform_leviOrbitSum (chosenLeviModel t.1)
    (a t.1) (ha t.1) (hindex t.1) (mu t.1)
    (μA := SourceMeasure.splitCenterSourceHaar (chosenLeviModel t.1) (a t.1) (ha t.1) K hK)
    hfin hνc hνμ' (d t.1) (componentAt ψ.val t.1)
    (@Finset.univ _ (Fintype.ofFinite
      (SemistandardWeylConjugacyQuotient i t.1.toLevi t.1.toLevi (C.centralizer_le t.1))))
    (fun w => targetOrbit C t t.1 (lift w)) O A x (sourceWeylScale hG C.presentation hK t.1 : ℂ)
    hin.levi_weights (hin.orbit_tempered A) hin.levi_xi_inv hin.levi_height_inv
    (Space.constantTermInd hin.constant_term hin.constant_term_estimate
      (rationalTranslationWeights K.isOpen hK hPK ρ) hin.levi_translations
      (schwartzPacket hG a ha mu d C.presentation hindex Q hK hPK ρ hmem t
        (rationalSemistandardThetaComponent a ha mu d t ψ.val)) x) ?hf
  case hf =>
    intro y
    refine ((hVI x y).2.2).trans ?_
    rw [Complex.real_smul]
    congr 1
    unfold semistandardWeylConjugacySum
    rw [integral_finsetSum _ (fun w _ => (hVI x y).2.1 w)]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact integral_constantTermWeylOrbit_eq_targetOrbit C hindex ψ t (lift w) x y
  refine h5b.trans ?_
  simp only [hmass1, ENNReal.toReal_one, Complex.ofReal_one, one_mul]
  rw [sum_ite_targetOrbit_eq_orbitWeylSum C t O lift hlift, orbitWeylSum_const,
    orbitWeylSum_const, Pi.smul_apply, Pi.smul_apply, semistandardCoefficientEval_smul,
    semistandardCoefficientEval_nsmul, componentAt_val]

set_option maxHeartbeats 1000000 in
/-- **Proposition VII.2.1 for invariant families at the source compact, from VI.4.1(ii).** Under
the hypotheses of `RationalSourceInvariantFourierWeylSumStatement` and the common-Levi
constant-term formula VI.4.1(ii) for the comparison data `C`, the conclusion is the Fourier
identity of that statement: the Fourier family of the Schwartz packet of the component at `t`,
evaluated at `⟨t.1, O⟩`, equals the source Weyl scale times the orbit Weyl sum of the invariant
family. The proof applies `fourierFamily_schwartzPacket_eq_orbitWeylSum`. Its mass hypothesis,
that the norm-one part `A_M ∩ M¹` of every split centre lies in `K`, is derived from the source
compact hypothesis `IsSourceCompactAt` by `SourceMeasure.mem_sourceCompact_of_mem_splitCenter`.
-/
theorem fourierFamily_schwartzPacket_eq_orbitWeylSum_of_isSourceCompactAt
    [∀ p, (mu p).IsInvInvariant]
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
    {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
    (hspecial : WeakExpansion.IsSpecialVertexCompact ν hi K)
    (hsrc : WaldspurgerSourceNormalization.IsSourceCompactAt i K.toSubgroup)
    {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)) (hρ : IsClosedSubgroup ρ)
    (hd : ∀ p, (d p).compact = K)
    (hmu : ∀ p, mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK)
    (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
    (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1)
      (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2))
    (hQ : ∀ t, (Q t).compact = K)
    (hmem : ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ)
    (hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
      (rationalXi hK hPK) (rationalHeight (F := F) ρ))
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
    (hT : ∀ (p : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
        ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
      HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) ρ)
        ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
          A.obj).representation)
    (ψ : rationalSemistandardThetaInvariantSections C) (t : Theta)
    (O : OrbitClass (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1))
    (h41 : CommonLeviConstantTermStatement C hindex Q hK hPK ρ hi) :
    letI := hG.finite_relativeWeylGroup i hi
    (letI := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK;
      rationalSemistandardFourierFamily hG hi hν hK hPK ρ hsw a ha mu d hdelta hT
        (schwartzPacket hG a ha mu d C.presentation hindex Q hK hPK ρ hmem t
          (rationalSemistandardThetaComponent a ha mu d t ψ.val)) ⟨t.1, O⟩) =
      (sourceWeylScale hG C.presentation hK t.1 : ℂ) •
        orbitWeylSum a ha mu t ⟨t.1, O⟩ (C.centralizer_le t.1) (fun _ => ψ.val.val ⟨t.1, O⟩) :=
  fourierFamily_schwartzPacket_eq_orbitWeylSum C hi hν hK hPK hspecial ρ hρ hd hmu hindex Q hQ
    hmem hsw hdelta hT ψ t O h41 fun p c hc hn =>
      SourceMeasure.mem_sourceCompact_of_mem_splitCenter (chosenLeviModel p) (a p) (ha p) hsrc c
        hc hn

/-- **Proposition VII.2.1 for invariant families at the source compact, reduced to VI.4.1(ii).**
The common-Levi constant-term formula VI.4.1(ii) (`CommonLeviConstantTermStatement`), for all
data, implies `RationalSourceInvariantFourierWeylSumStatement`. -/
theorem rationalSourceInvariantFourierWeylSumStatement_of_commonLeviConstantTerm
    (h41 : ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
      (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
      (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S)
      (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
      (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
      (N : ℕ) [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
      (T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F)))
      [∀ p, IsAffine (T p).X.left]
      (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
      [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
      [∀ p, (rationalPoints.map (a p)).range.Normal]
      [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
      [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
      (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
      [∀ p, (mu p).IsHaarMeasure]
      (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
      (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
      (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
      (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
        OrbitPacketData (C.presentation t.1)
          (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)),
      CommonLeviConstantTermStatement C hindex Q hK hPK ρ hi) :
    RationalSourceInvariantFourierWeylSumStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ hG S i hi ν hν K hK hPK hspecial hsrc N _ ρ hρ T _ a ha _ _ _ _ mu _ _ d
    hd hmu hindex C Q hQ hmem hsw hdelta hT ψ t O
  exact fourierFamily_schwartzPacket_eq_orbitWeylSum_of_isSourceCompactAt C hi hν hK hPK hspecial
    hsrc ρ hρ hd hmu hindex Q hQ hmem hsw hdelta hT ψ t O
    (h41 F G hG S i hi ν K hK hPK N ρ T a ha mu d hindex C Q)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard.WavePacketPairing

/-- **Waldspurger, Proposition VII.2.1, at the source compact, for the components of an
invariant family.** For every Weyl section comparison `C`, every `C`-invariant finite-support
smooth family `ψ`, every full index `t = (P, O)` and every orbit `O'` of the Levi `M` of `P`,
the Fourier family of the Schwartz packet `f_{ψ[O, P]}` at `(O', P)` is `γ(G|M) c(G|M)²` times
the sum, over the classes `s ∈ W(G|M)` with `s O = O'`, of `ψ[O', P]`. The common-Levi
constant-term formula VI.4.1(ii) (`commonLeviConstantTerm`) supplies the input of
`rationalSourceInvariantFourierWeylSumStatement_of_commonLeviConstantTerm`. -/
theorem rationalSourceInvariantFourierWeylSum :
    RationalSourceInvariantFourierWeylSumStatement.{u, uV} :=
  rationalSourceInvariantFourierWeylSumStatement_of_commonLeviConstantTerm (by
    intro F _ _ _ _ G _ _ hG S i hi ν K hK hPK N _ ρ T _ a ha _ _ _ _ mu _ d hindex C Q
    exact commonLeviConstantTerm C hindex Q hK hPK ρ hi)

end Langlands.HarishChandraSchwartz
