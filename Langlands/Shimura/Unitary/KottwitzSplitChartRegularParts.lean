import Langlands.Shimura.Unitary.KottwitzSplitChartMatchingReduction

/-! # The regular semisimple case of Kottwitz's matching at the split charts, in six parts -/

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

section Representatives

variable {G : Type*} [Group G] {twist : G →* G} {X : Set G}

/-- If the elements of `X` are pairwise twisted conjugate, a family of representatives of
the twisted classes in `X` has at most one member. -/
theorem ConjugacyRepresentatives.subsingleton_of_forall
    (r : ConjugacyRepresentatives twist X)
    (h : ∀ x ∈ X, ∀ x' ∈ X, IsTwistedConjugate ⊤ twist x x') :
    Subsingleton (Fin r.count) :=
  ⟨fun i k => r.distinct i k (h _ (r.rep i).2 _ (r.rep k).2)⟩

/-- A family of representatives of the twisted classes in an empty set is empty. -/
theorem ConjugacyRepresentatives.isEmpty_of_empty
    (r : ConjugacyRepresentatives twist X) (h : ∀ x, x ∉ X) :
    IsEmpty (Fin r.count) :=
  ⟨fun i => h _ (r.rep i).2⟩

end Representatives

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

local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
/-- Stable conjugacy is reflexive. -/
theorem isStablyConjugate_refl (gamma : LocalPoints σ (rationalPrimePlace p)) :
    IsStablyConjugate gamma gamma :=
  ⟨1, by simp⟩

variable (D) in
/-- Norm association of Haar measures on the centralizer of `x` and on the twisted
centralizer of `delta`: some `y` in the extension group conjugates the ordered norm of
`delta` to the scalar extension of `x`, and the two measures have the same image in the
extension group, the first by conjugation by `y` and the second by scalar extension. -/
def IsNormAssociatedHaar (x : LocalPoints σ (rationalPrimePlace p)) (delta : D.ExtensionPoints)
    (mx : Measure (twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x))
    (md : letI := D.extension.localData.topology
      Measure (twistedCentralizer D.twist delta)) : Prop :=
  letI := D.extension.localData.topology
  ∃ y : D.ExtensionPoints, y⁻¹ * D.norm delta * y = D.extendPoints x ∧
    Measure.map (fun g : twistedCentralizer D.twist delta => y⁻¹ * (g : D.ExtensionPoints) * y)
        md =
      Measure.map (fun t : twistedCentralizer (MonoidHom.id _) x =>
        D.extendPoints (t : LocalPoints σ (rationalPrimePlace p))) mx

/-- Part 1 at `gamma`: any two elements of the base group stably conjugate to `gamma` are
conjugate in the base group. -/
def StableClassIsConjugacyClassAt (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  ∀ x x' : LocalPoints σ (rationalPrimePlace p), IsStablyConjugate gamma x →
    IsStablyConjugate gamma x' →
    IsTwistedConjugate ⊤ (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x x'

variable (D) in
/-- Part 2 at `gamma`: any two elements of the extension group whose ordered norms are
stably conjugate to `gamma` are Frobenius twisted conjugate. -/
def NormFibreIsTwistedClassAt (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  ∀ delta delta' : D.ExtensionPoints, D.IsNormOf gamma delta → D.IsNormOf gamma delta' →
    IsTwistedConjugate ⊤ D.twist delta delta'

variable (D) in
/-- Part 3 at `gamma`: the centralizer model of an element stably conjugate to `gamma` and
the twisted centralizer model of an element whose norm is stably conjugate to `gamma` have
the same split rank. -/
def CentralizerSplitRanksAgreeAt (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  letI := D.extensionAlgebra
  letI := D.extensionScalarTower
  ∀ (x : LocalPoints σ (rationalPrimePlace p)) (delta : D.ExtensionPoints),
    IsStablyConjugate gamma x → D.IsNormOf gamma delta →
    ∀ (IF : CentralizerModel (p := p) (AlgHom.id (BaseField p) (BaseField p)) x)
      (IU : CentralizerModel (p := p) D.extensionFrobenius delta),
      GroupScheme.splitRank IF.group = GroupScheme.splitRank IU.group

variable (D) in
/-- Part 4 at `gamma`: centralizer Haar measures normalized by the same tangent volume
(`CentralizerTangentVolume.AssociatedOrdinaryHaar` and `AssociatedTwistedHaar`) are norm
associated. -/
def TangentHaarNormAssociatedAt (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  letI := D.extension.localData.topology
  ∀ (V : CentralizerTangentVolume gamma) (x : LocalPoints σ (rationalPrimePlace p))
    (delta : D.ExtensionPoints), IsStablyConjugate gamma x → D.IsNormOf gamma delta →
    ∀ (mx : Measure (twistedCentralizer (MonoidHom.id _) x))
      (md : Measure (twistedCentralizer D.twist delta)),
      V.AssociatedOrdinaryHaar x mx → V.AssociatedTwistedHaar D delta md →
      IsNormAssociatedHaar D x delta mx md

/-- Part 5 at `gamma`: for an element `x` stably conjugate to `gamma` and an element `delta`
whose norm is stably conjugate to `gamma`, with ambient Haar measures giving the
hyperspecial levels volume one, norm associated centralizer Haar measures and compatible
quotient measures, the orbital integral of `f_j` at `x` and the twisted orbital integral of
`φ_j` at `delta` converge and are equal. -/
def RegularOrbitalIdentityAt (B : SphericalBaseChange hΦ D)
    (gamma : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  letI := D.extension.localData.topology
  letI := D.extension.localData.valuativeRel
  letI := D.extension.localData.localField
  let G := LocalPoints σ (rationalPrimePlace p)
  let idG := MonoidHom.id G
  let f := complexHeckeFunction B.fj
  let phi := complexHeckeFunction D.phi
  ∀ (x : G) (delta : D.ExtensionPoints), IsStablyConjugate gamma x → D.IsNormOf gamma delta →
    ∀ (mF : Measure G) (mU : Measure D.ExtensionPoints),
      mF.IsHaarMeasure → mU.IsHaarMeasure → mF.IsMulRightInvariant → mU.IsMulRightInvariant →
      mF (c.level : Set G) = 1 → mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1 →
      ∀ (mx : Measure (twistedCentralizer idG x)) [mx.IsHaarMeasure] [mx.IsMulRightInvariant]
        (md : Measure (twistedCentralizer D.twist delta)) [md.IsHaarMeasure]
        [md.IsMulRightInvariant]
        (nx : Measure (LeftQuotient (twistedCentralizer idG x)))
        (nd : Measure (LeftQuotient (twistedCentralizer D.twist delta))),
        IsCompatible (twistedCentralizer idG x) mF mx nx →
        IsCompatible (twistedCentralizer D.twist delta) mU md nd →
        IsNormAssociatedHaar D x delta mx md →
        Integrable (twistedOrbitFunction idG x f) nx ∧
        Integrable (twistedOrbitFunction D.twist delta phi) nd ∧
        twistedOrbitalIntegral idG x nx f = twistedOrbitalIntegral D.twist delta nd phi

/-- Part 6 at `gamma`: if `gamma` is not a norm, then at every element `x` stably conjugate
to `gamma`, for every ambient Haar measure giving the hyperspecial level volume one, every
centralizer Haar measure and every compatible quotient measure, the orbital integral of
`f_j` at `x` converges and vanishes. -/
def RegularOrbitalVanishingAt (B : SphericalBaseChange hΦ D)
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
        Integrable (twistedOrbitFunction idG x f) nx ∧ twistedOrbitalIntegral idG x nx f = 0

/-- The six parts at `gamma` give the matching clause at `gamma`. -/
theorem stableOrbitalMatchingAt_of_parts (B : SphericalBaseChange hΦ D)
    (gamma : LocalPoints σ (rationalPrimePlace p))
    (h1 : StableClassIsConjugacyClassAt gamma) (h2 : NormFibreIsTwistedClassAt D gamma)
    (h3 : CentralizerSplitRanksAgreeAt D gamma) (h4 : TangentHaarNormAssociatedAt D gamma)
    (h5 : RegularOrbitalIdentityAt B gamma) (h6 : RegularOrbitalVanishingAt B gamma) :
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
    by_cases hnorm : ∃ delta : D.ExtensionPoints, D.IsNormOf gamma delta
    · obtain ⟨delta, hdelta⟩ := hnorm
      obtain ⟨k₀, -⟩ := rU.covers ⟨delta, hdelta⟩
      have key : ∀ i k, _ := fun i k =>
        letI := oF.haar (rF.rep i)
        letI := oF.rightInvariant (rF.rep i)
        letI := oU.haar (rU.rep k)
        letI := oU.rightInvariant (rU.rep k)
        h5 (rF.rep i) (rU.rep k) (hrepF i) (hrepU k) mF mU hmF hmU hrF hrU hlevF hlevU
          (oF.centralizer (rF.rep i)) (oU.centralizer (rU.rep k))
          (oF.quotient (rF.rep i)) (oU.quotient (rU.rep k))
          (oF.compatible (rF.rep i)) (oU.compatible (rU.rep k))
          (h4 V (rF.rep i) (rU.rep k) (hrepF i) (hrepU k) _ _ (hassF i) (hassU k))
      refine ⟨fun i => (key i k₀).1, fun k => (key i₀ k).2.1, ?_, fun h => (h ⟨delta, hdelta⟩).elim⟩
      simp only [ConjugacyRepresentatives.signedOrbitalIntegral]
      rw [Fintype.sum_subsingleton _ i₀, Fintype.sum_subsingleton _ k₀, (key i₀ k₀).2.2]
      congr 1
      simp only [centralizerSign, h3 (rF.rep i₀) (rU.rep k₀) (hrepF i₀) (hrepU k₀) (IF i₀) (IU k₀)]
    · have : IsEmpty (Fin rU.count) :=
        rU.isEmpty_of_empty fun x hx => hnorm ⟨x, hx⟩
      have key : ∀ i, _ := fun i =>
        letI := oF.haar (rF.rep i)
        letI := oF.rightInvariant (rF.rep i)
        h6 hnorm (rF.rep i) (hrepF i) mF hmF hrF hlevF (oF.centralizer (rF.rep i))
          (oF.quotient (rF.rep i)) (oF.compatible (rF.rep i))
      have hSO : rF.signedOrbitalIntegral oF (fun i => centralizerSign Q (IF i).group (innerF i))
          (complexHeckeFunction B.fj) = 0 := by
        simp only [ConjugacyRepresentatives.signedOrbitalIntegral]
        rw [Fintype.sum_subsingleton _ i₀, (key i₀).2, mul_zero]
      refine ⟨fun i => (key i).1, fun k => isEmptyElim k, ?_, fun _ => hSO⟩
      rw [hSO]
      simp only [ConjugacyRepresentatives.signedOrbitalIntegral, Finset.univ_eq_empty,
        Finset.sum_empty]

end At

/-- Part 1: at every regular semisimple element of the base group of a split chart, the
stable class is one conjugacy class. -/
def SplitChartRegularStableClassStatement : Prop :=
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
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsRegularSemisimple D.geometric gamma →
        StableClassIsConjugacyClassAt gamma

/-- Part 2: at every regular semisimple element of the base group of a split chart, the
elements of the extension group with norm stably conjugate to it form at most one twisted
conjugacy class. -/
def SplitChartRegularNormFibreStatement : Prop :=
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
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsRegularSemisimple D.geometric gamma →
        NormFibreIsTwistedClassAt D gamma

/-- Part 3: at every regular semisimple element of the base group of a split chart, the
ordinary and twisted centralizer models have the same split rank. -/
def SplitChartRegularSplitRankStatement : Prop :=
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
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsRegularSemisimple D.geometric gamma →
        CentralizerSplitRanksAgreeAt D gamma

/-- Part 4: at every regular semisimple element of the base group of a split chart,
centralizer Haar measures normalized by one tangent volume are norm associated. -/
def SplitChartRegularTangentHaarStatement : Prop :=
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
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsRegularSemisimple D.geometric gamma →
        TangentHaarNormAssociatedAt D gamma

/-- Part 5: at every regular semisimple element of the base group of a split chart, the
orbital integrals of `f_j` and `φ_j` agree for norm associated centralizer measures. -/
def SplitChartRegularOrbitalIdentityStatement : Prop :=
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
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsRegularSemisimple D.geometric gamma →
        RegularOrbitalIdentityAt B gamma

/-- Part 6: at every regular semisimple element of the base group of a split chart that is
not a norm, the orbital integrals of `f_j` vanish. -/
def SplitChartRegularOrbitalVanishingStatement : Prop :=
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
      ∀ gamma : LocalPoints σ (rationalPrimePlace p), IsRegularSemisimple D.geometric gamma →
        RegularOrbitalVanishingAt B gamma

/-- The six parts give Kottwitz's matching at the regular semisimple elements of the split
charts. -/
theorem splitChartRegularStableOrbitalMatching_of_parts
    (h1 : SplitChartRegularStableClassStatement.{u, v, w, uU})
    (h2 : SplitChartRegularNormFibreStatement.{u, v, w, uU})
    (h3 : SplitChartRegularSplitRankStatement.{u, v, w, uU})
    (h4 : SplitChartRegularTangentHaarStatement.{u, v, w, uU})
    (h5 : SplitChartRegularOrbitalIdentityStatement.{u, v, w, uU})
    (h6 : SplitChartRegularOrbitalVanishingStatement.{u, v, w, uU}) :
    SplitChartRegularStableOrbitalMatchingStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ hsplit c θ Φ hΦ nfun j D B hK hj gamma
    hreg
  exact stableOrbitalMatchingAt_of_parts B gamma
    (h1 E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj gamma hreg)
    (h2 E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj gamma hreg)
    (h3 E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj gamma hreg)
    (h4 E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj gamma hreg)
    (h5 E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj gamma hreg)
    (h6 E K A σ n p hsplit c θ Φ hΦ nfun j D B hK hj gamma hreg)

end Langlands.Shimura.KottwitzLocal
