import Langlands.Shimura.Unitary.KottwitzSplitChartRegularParts

/-! # The passage to all semisimple elements in Kottwitz's matching at the split charts,
in five parts -/

noncomputable section

open NumberField MeasureTheory
open scoped BigOperators

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual BaseChange TraceFormula
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.QuotientIntegration

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section At

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {D : TestDatum.{u, v, w, uU} c θ nfun j}

private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- Integrability at `gamma`: for every element `x` stably conjugate to `gamma`, every
ambient Haar measure giving the hyperspecial level volume one, every centralizer Haar
measure and every compatible quotient measure, the orbit function of `f_j` at `x` is
integrable; and likewise for the twisted orbit function of `φ_j` at every element `delta`
whose ordered norm is stably conjugate to `gamma`. -/
def SemisimpleOrbitalIntegrabilityAt (B : SphericalBaseChange hΦ D)
    (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  letI := D.extension.localData.topology
  letI := D.extension.localData.valuativeRel
  letI := D.extension.localData.localField
  let G := LocalPoints σ (rationalPrimePlace p)
  let idG := MonoidHom.id G
  let f := complexHeckeFunction B.fj
  let phi := complexHeckeFunction D.phi
  (∀ x : G, IsStablyConjugate gamma x →
    ∀ mF : Measure G, mF.IsHaarMeasure → mF.IsMulRightInvariant → mF (c.level : Set G) = 1 →
      ∀ (mx : Measure (twistedCentralizer idG x)) [mx.IsHaarMeasure] [mx.IsMulRightInvariant]
        (nx : Measure (LeftQuotient (twistedCentralizer idG x))),
        IsCompatible (twistedCentralizer idG x) mF mx nx →
        Integrable (twistedOrbitFunction idG x f) nx) ∧
  (∀ delta : D.ExtensionPoints, D.IsNormOf gamma delta →
    ∀ mU : Measure D.ExtensionPoints, mU.IsHaarMeasure → mU.IsMulRightInvariant →
      mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1 →
      ∀ (md : Measure (twistedCentralizer D.twist delta)) [md.IsHaarMeasure]
        [md.IsMulRightInvariant]
        (nd : Measure (LeftQuotient (twistedCentralizer D.twist delta))),
        IsCompatible (twistedCentralizer D.twist delta) mU md nd →
        Integrable (twistedOrbitFunction D.twist delta phi) nd)

/-- The orbital identity at `gamma`: for an element `x` stably conjugate to `gamma` and an
element `delta` whose ordered norm is stably conjugate to `gamma`, with ambient Haar
measures giving the hyperspecial levels volume one, centralizer Haar measures normalized by
one tangent volume, compatible quotient measures and integrable orbit functions, the orbital
integral of `f_j` at `x` is the twisted orbital integral of `φ_j` at `delta` times
`(-1) ^ (r_x - r_delta)`, where `r_x` and `r_delta` are the split ranks of models of the
centralizer of `x` and of the twisted centralizer of `delta`. -/
def SingularOrbitalIdentityAt (B : SphericalBaseChange hΦ D)
    (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  letI := D.extension.localData.topology
  letI := D.extension.localData.valuativeRel
  letI := D.extension.localData.localField
  letI := D.extensionAlgebra
  letI := D.extensionScalarTower
  let G := LocalPoints σ (rationalPrimePlace p)
  let idG := MonoidHom.id G
  let f := complexHeckeFunction B.fj
  let phi := complexHeckeFunction D.phi
  ∀ (x : G) (delta : D.ExtensionPoints), IsStablyConjugate gamma x → D.IsNormOf gamma delta →
    ∀ (mF : Measure G) (mU : Measure D.ExtensionPoints),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (c.level : Set G) = 1 → mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1 →
      ∀ (V : CentralizerTangentVolume gamma)
        (mx : Measure (twistedCentralizer idG x)) [mx.IsHaarMeasure] [mx.IsMulRightInvariant]
        (md : Measure (twistedCentralizer D.twist delta)) [md.IsHaarMeasure]
        [md.IsMulRightInvariant]
        (nx : Measure (LeftQuotient (twistedCentralizer idG x)))
        (nd : Measure (LeftQuotient (twistedCentralizer D.twist delta))),
        IsCompatible (twistedCentralizer idG x) mF mx nx →
        IsCompatible (twistedCentralizer D.twist delta) mU md nd →
        V.AssociatedOrdinaryHaar x mx → V.AssociatedTwistedHaar D delta md →
        Integrable (twistedOrbitFunction idG x f) nx →
        Integrable (twistedOrbitFunction D.twist delta phi) nd →
        ∀ (IF : CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p)) x)
          (IU : CentralizerModel (p := p) D.extensionFrobenius delta),
          twistedOrbitalIntegral idG x nx f =
            (-1 : ℂ) ^ (((GroupScheme.splitRank IF.group).toNat : ℤ) -
              (GroupScheme.splitRank IU.group).toNat) *
              twistedOrbitalIntegral D.twist delta nd phi

/-- The vanishing at `gamma`: if `gamma` is not a norm, then at every element `x` stably
conjugate to `gamma`, for every ambient Haar measure giving the hyperspecial level volume
one, every centralizer Haar measure and every compatible quotient measure for which the
orbit function of `f_j` is integrable, the orbital integral of `f_j` at `x` vanishes. -/
def SingularOrbitalVanishingAt (B : SphericalBaseChange hΦ D)
    (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  let G := LocalPoints σ (rationalPrimePlace p)
  let idG := MonoidHom.id G
  let f := complexHeckeFunction B.fj
  (¬ ∃ delta : D.ExtensionPoints, D.IsNormOf gamma delta) →
  ∀ x : G, IsStablyConjugate gamma x →
    ∀ mF : Measure G, mF.IsHaarMeasure → mF.IsMulRightInvariant → mF (c.level : Set G) = 1 →
      ∀ (mx : Measure (twistedCentralizer idG x)) [mx.IsHaarMeasure] [mx.IsMulRightInvariant]
        (nx : Measure (LeftQuotient (twistedCentralizer idG x))),
        IsCompatible (twistedCentralizer idG x) mF mx nx →
        Integrable (twistedOrbitFunction idG x f) nx →
        twistedOrbitalIntegral idG x nx f = 0

/-- The five parts at `gamma` give the matching clause at `gamma`. -/
theorem stableOrbitalMatchingAt_of_singularParts (B : SphericalBaseChange hΦ D)
    (gamma : LocalPoints σ (rationalPrimePlace p))
    (h1 : StableClassIsConjugacyClassAt gamma) (h2 : NormFibreIsTwistedClassAt D gamma)
    (h3 : SemisimpleOrbitalIntegrabilityAt B gamma) (h4 : SingularOrbitalIdentityAt B gamma)
    (h5 : SingularOrbitalVanishingAt B gamma) :
    StableOrbitalMatchingAt B gamma := by
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  let := D.extension.localData.localField
  let := D.extensionAlgebra
  have := D.extensionScalarTower
  intro _hss
  have hX : ∀ x ∈ {x : LocalPoints σ (rationalPrimePlace p) | IsStablyConjugate gamma x},
      ∀ x' ∈ {x : LocalPoints σ (rationalPrimePlace p) | IsStablyConjugate gamma x},
      IsTwistedConjugate ⊤ (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x x' :=
    fun x hx x' hx' => h1 x x' hx hx'
  have hY : ∀ x ∈ {x : D.ExtensionPoints | D.IsNormOf gamma x},
      ∀ x' ∈ {x : D.ExtensionPoints | D.IsNormOf gamma x},
      IsTwistedConjugate ⊤ D.twist x x' :=
    fun x hx x' hx' => h2 x x' hx hx'
  refine ⟨⟨{ count := 1,
              rep := fun _ => ⟨gamma, isStablyConjugate_refl gamma⟩,
              covers := fun x => ⟨0, hX _ (isStablyConjugate_refl gamma) _ x.2⟩,
              distinct := fun i k _ => Subsingleton.elim i k }⟩, ?_, ?_⟩
  · by_cases hnorm : ∃ delta : D.ExtensionPoints, D.IsNormOf gamma delta
    · obtain ⟨delta, hdelta⟩ := hnorm
      exact ⟨{ count := 1,
               rep := fun _ => ⟨delta, hdelta⟩,
               covers := fun y => ⟨0, hY _ hdelta _ y.2⟩,
               distinct := fun i k _ => Subsingleton.elim i k }⟩
    · exact ⟨{ count := 0,
               rep := fun i => i.elim0,
               covers := fun y => (hnorm ⟨y.1, y.2⟩).elim,
               distinct := fun i => i.elim0 }⟩
  · intro rF rU mF mU hmF hmU hrF hrU hlevF hlevU oF oU V Q IF IU innerF innerU hassF hassU
    have := rF.subsingleton_of_forall hX
    have := rU.subsingleton_of_forall hY
    obtain ⟨i₀, -⟩ := rF.covers ⟨gamma, isStablyConjugate_refl gamma⟩
    have hrepF : ∀ i, IsStablyConjugate gamma (rF.rep i : LocalPoints σ (rationalPrimePlace p)) :=
      fun i => (rF.rep i).2
    have hrepU : ∀ k, D.IsNormOf gamma (rU.rep k : D.ExtensionPoints) := fun k => (rU.rep k).2
    have intF : ∀ i, _ := fun i =>
      letI := oF.haar (rF.rep i)
      letI := oF.rightInvariant (rF.rep i)
      h3.1 (rF.rep i) (hrepF i) mF hmF hrF hlevF (oF.centralizer (rF.rep i))
        (oF.quotient (rF.rep i)) (oF.compatible (rF.rep i))
    have intU : ∀ k, _ := fun k =>
      letI := oU.haar (rU.rep k)
      letI := oU.rightInvariant (rU.rep k)
      h3.2 (rU.rep k) (hrepU k) mU hmU hrU hlevU (oU.centralizer (rU.rep k))
        (oU.quotient (rU.rep k)) (oU.compatible (rU.rep k))
    by_cases hnorm : ∃ delta : D.ExtensionPoints, D.IsNormOf gamma delta
    · obtain ⟨delta, hdelta⟩ := hnorm
      obtain ⟨k₀, -⟩ := rU.covers ⟨delta, hdelta⟩
      have key : ∀ i k, _ := fun i k =>
        letI := oF.haar (rF.rep i)
        letI := oF.rightInvariant (rF.rep i)
        letI := oU.haar (rU.rep k)
        letI := oU.rightInvariant (rU.rep k)
        h4 (rF.rep i) (rU.rep k) (hrepF i) (hrepU k) mF mU hmF hmU hrF hrU hlevF hlevU V
          (oF.centralizer (rF.rep i)) (oU.centralizer (rU.rep k))
          (oF.quotient (rF.rep i)) (oU.quotient (rU.rep k))
          (oF.compatible (rF.rep i)) (oU.compatible (rU.rep k))
          (hassF i) (hassU k) (intF i) (intU k) (IF i) (IU k)
      refine ⟨intF, intU, ?_, fun h => (h ⟨delta, hdelta⟩).elim⟩
      simp only [ConjugacyRepresentatives.signedOrbitalIntegral]
      rw [Fintype.sum_subsingleton _ i₀, Fintype.sum_subsingleton _ k₀, key i₀ k₀]
      simp only [centralizerSign]
      rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      congr 2
      ring
    · have : IsEmpty (Fin rU.count) :=
        rU.isEmpty_of_empty fun x hx => hnorm ⟨x, hx⟩
      have key : ∀ i, _ := fun i =>
        letI := oF.haar (rF.rep i)
        letI := oF.rightInvariant (rF.rep i)
        h5 hnorm (rF.rep i) (hrepF i) mF hmF hrF hlevF (oF.centralizer (rF.rep i))
          (oF.quotient (rF.rep i)) (oF.compatible (rF.rep i)) (intF i)
      have hSO : rF.signedOrbitalIntegral oF (fun i => centralizerSign Q (IF i).group (innerF i))
          (complexHeckeFunction B.fj) = 0 := by
        simp only [ConjugacyRepresentatives.signedOrbitalIntegral]
        rw [Fintype.sum_subsingleton _ i₀, key i₀, mul_zero]
      refine ⟨intF, fun k => isEmptyElim k, ?_, fun _ => hSO⟩
      rw [hSO]
      simp only [ConjugacyRepresentatives.signedOrbitalIntegral, Finset.univ_eq_empty,
        Finset.sum_empty]

end At

/-- Part 1: at every semisimple element of the base group of a split chart, the stable
class is one conjugacy class. -/
def SplitChartSemisimpleStableClassStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime],
    IsSplitAbovePrime E K p →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
      (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j) (_B : SphericalBaseChange hΦ D),
      IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsSemisimple D.geometric gamma →
        StableClassIsConjugacyClassAt gamma

/-- Part 2: at every semisimple element of the base group of a split chart, the elements
of the extension group with ordered norm stably conjugate to it form at most one twisted
conjugacy class. -/
def SplitChartSemisimpleNormFibreStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime],
    IsSplitAbovePrime E K p →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
      (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j) (_B : SphericalBaseChange hΦ D),
      IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsSemisimple D.geometric gamma →
        NormFibreIsTwistedClassAt D gamma

/-- Part 3: at every semisimple element of the base group of a split chart, the orbit
functions of `f_j` and the twisted orbit functions of `φ_j` are integrable. -/
def SplitChartSemisimpleIntegrabilityStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime],
    IsSplitAbovePrime E K p →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
      (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D),
      IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsSemisimple D.geometric gamma →
        SemisimpleOrbitalIntegrabilityAt B gamma

/-- Part 4: if the matching holds at every regular semisimple element of the base group of
a split chart, then at every semisimple element the orbital integral of `f_j` is the
twisted orbital integral of `φ_j` times the sign `(-1) ^ (r_x - r_delta)` of the split
ranks of the centralizer models, for centralizer Haar measures normalized by one tangent
volume. -/
def SplitChartSingularOrbitalIdentityStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime],
    IsSplitAbovePrime E K p →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
      (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D),
      IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
      (∀ gamma : LocalPoints σ (rationalPrimePlace p), IsRegularSemisimple D.geometric gamma →
        StableOrbitalMatchingAt B gamma) →
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsSemisimple D.geometric gamma →
        SingularOrbitalIdentityAt B gamma

/-- Part 5: if the matching holds at every regular semisimple element of the base group of
a split chart, then at every semisimple element that is not a norm the orbital integrals
of `f_j` vanish. -/
def SplitChartSingularOrbitalVanishingStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] (σ : SecondKindInvolution E K A) (n p : ℕ) [Fact p.Prime],
    IsSplitAbovePrime E K p →
    ∀ (c : UnramifiedChart σ (rationalPrimePlace p) n) (θ : ℂ →+* PadicAlgCl p)
      (Φ : (E →+* ℝ) → (K →+* ℂ)) (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ)
      (j : ℕ) (D : TestDatum.{u, v, w, uU} c θ nfun j) (B : SphericalBaseChange hΦ D),
      IsUnramifiedAt (rationalPrimePlace p) K → 0 < j →
      (∀ gamma : LocalPoints σ (rationalPrimePlace p), IsRegularSemisimple D.geometric gamma →
        StableOrbitalMatchingAt B gamma) →
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsSemisimple D.geometric gamma →
        SingularOrbitalVanishingAt B gamma

/-- The reduction of the singular passage at the split charts to its five parts. -/
def SplitChartSingularPassagePartsStatement : Prop :=
  SplitChartSemisimpleStableClassStatement.{u, v, w, uU} →
  SplitChartSemisimpleNormFibreStatement.{u, v, w, uU} →
  SplitChartSemisimpleIntegrabilityStatement.{u, v, w, uU} →
  SplitChartSingularOrbitalIdentityStatement.{u, v, w, uU} →
  SplitChartSingularOrbitalVanishingStatement.{u, v, w, uU} →
  SplitChartSingularPassageStatement.{u, v, w, uU}

/-- The five parts give the singular passage at the split charts. -/
theorem splitChartSingularPassage_of_parts :
    SplitChartSingularPassagePartsStatement.{u, v, w, uU} := by
  intro h1 h2 h3 h4 h5 E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ hsplit c θ Φ hΦ nfun j D
    B hK hj hreg gamma hss
  exact stableOrbitalMatchingAt_of_singularParts B gamma
    (h1 E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj gamma hss)
    (h2 E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj gamma hss)
    (h3 E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj gamma hss)
    (h4 E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj hreg gamma hss)
    (h5 E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj hreg gamma hss) hss

end Langlands.Shimura.KottwitzLocal
