import Langlands.Shimura.PEL.HarrisKottwitzRealInputs
import Langlands.Shimura.PEL.HarrisKottwitzClosedOrbits

/-! # Kottwitz's Lemma 3.1 for the Harris group from its regular case and the limit step

Kottwitz proves his Lemma 3.1 first at regular semisimple points, with Harish-Chandra's
results on discrete series, and then passes to all semisimple points with Shelstad's
Lemma 2.9.3. The module states the regular case, the elliptic limit covered by
Shelstad's lemma and the vanishing at non-elliptic semisimple points, which that lemma
does not cover, as propositions in the vocabulary of
`Langlands.Shimura.PEL.HarrisKottwitzRealTests` and
`Langlands.Shimura.PEL.HarrisKottwitzRealInputs`. It proves that together they imply
`HarrisPseudoCoefficientStableOrbitalStatement` and does not prove the three
propositions. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- A real point is regular semisimple when its matrix at every real place has `n`
distinct complex eigenvalues, so that its centralizer in the complex group is a
maximal torus. -/
def IsRegularSemisimple (γ : G) : Prop :=
  ∀ τ : E →+* ℝ, (pointMatrices D C γ τ).charpoly.roots.Nodup

/-- Kottwitz's sign of the compact inner form is `1` at a regular semisimple point: every
eigenvalue is simple, so every quasi-split unitary block has size one. -/
theorem compactFormSign_eq_one_of_isRegularSemisimple {γ : G}
    (hγ : IsRegularSemisimple D C γ) : compactFormSign D C γ = 1 := by
  classical
  show (-1 : ℂ) ^ (∑ τ : E →+* ℝ, ∑ z ∈ (pointMatrices D C γ τ).charpoly.roots.toFinset,
    if Complex.normSq z = (multiplier σ γ : ℝ)
    then ((pointMatrices D C γ τ).charpoly.rootMultiplicity z / 2) *
      ((pointMatrices D C γ τ).charpoly.rootMultiplicity z -
        (pointMatrices D C γ τ).charpoly.rootMultiplicity z / 2)
    else 0) = 1
  rw [Finset.sum_eq_zero, pow_zero]
  intro τ _
  refine Finset.sum_eq_zero fun z hz => ?_
  have hm : (pointMatrices D C γ τ).charpoly.rootMultiplicity z = 1 := by
    rw [← Polynomial.count_roots]
    exact Multiset.count_eq_one_of_mem (hγ τ) (Multiset.mem_toFinset.mp hz)
  simp [hm]

/-- A regular semisimple point is semisimple: its characteristic polynomials are
separable and annihilate the matrices. -/
theorem IsRegularSemisimple.isSemisimple {γ : G} (hγ : IsRegularSemisimple D C γ) :
    IsSemisimple D C γ := by
  intro τ
  have hsep : (pointMatrices D C γ τ).charpoly.Separable :=
    (Polynomial.nodup_roots_iff_of_splits (pointMatrices D C γ τ).charpoly_monic.ne_zero
      (IsAlgClosed.splits _)).1 (hγ τ)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
  have := LinearMap.aeval_self_charpoly (Matrix.toLin' (pointMatrices D C γ τ))
  rwa [Matrix.charpoly_toLin'] at this

section Vanishing

variable [Module.Finite ℚ A]

/-- The stable orbital integrals vanish at every regular semisimple point that is not
elliptic, for every choice of stable-class measures. This is the vanishing clause of
`HasStableOrbitalValues` on the regular locus, Shelstad's hypothesis (2.9.1). -/
def HasRegularNonEllipticVanishing (μ : Measure G₁) (f : G → ℂ) : Prop :=
  ∀ γ : G, IsRegularSemisimple D C γ → ¬ IsElliptic D C γ →
    ∀ M : StableClassMeasures D C μ γ, stableOrbitalIntegral D C M f = 0

end Vanishing

section Values

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  [FiniteDimensional L W] [Module.Finite ℚ A]

/-- The two value assertions of `HasStableOrbitalValues` at one point `γ`: for every
choice of stable-class measures, the signed stable orbital integral vanishes when `γ`
is not elliptic, and for elliptic `γ` it equals
`compactFormSign D C γ * tr ξ(γ) / vol(compact form measure)`. -/
def HasStableOrbitalValuesAt (μ : Measure G₁) (f : G → ℂ) (γ : G) : Prop :=
  ∀ M : StableClassMeasures D C μ γ,
    (¬ IsElliptic D C γ → stableOrbitalIntegral D C M f = 0) ∧
    ∀ e : IsElliptic D C γ, stableOrbitalIntegral D C M f =
      compactFormSign D C γ * LinearMap.trace ℂ (ℂ ⊗[L] W) (D.coefficientRepresentation ρ γ) /
        (((M.compactForm e).measure Set.univ).toReal : ℂ)

/-- Kottwitz's stable orbital formula at every regular semisimple point. -/
def HasRegularStableOrbitalValues (μ : Measure G₁) (f : G → ℂ) : Prop :=
  ∀ γ : G, IsRegularSemisimple D C γ → HasStableOrbitalValuesAt D C ρ μ f γ

omit [FiniteDimensional L W] in
/-- For a test function, the stable orbital formula at every semisimple point gives
`HasStableOrbitalValues`: the integrability of the orbital integrands holds on every
closed semisimple orbit. -/
theorem hasStableOrbitalValues_of_hasStableOrbitalValuesAt
    {χ : Subgroup.center G →* ℂˣ} (f : TestFunction σ χ) {μ : Measure G₁}
    (hf : ∀ γ : G, IsSemisimple D C γ → HasStableOrbitalValuesAt D C ρ μ f.toFun γ) :
    HasStableOrbitalValues D C ρ μ f.toFun := by
  intro γ hγ M
  obtain ⟨hzero, hell⟩ := hf γ hγ M
  exact ⟨fun i => integrable_orbitalTest_of_isSemisimple D C f _ (M.semisimple i) (M.orbital i),
    hzero, hell⟩

omit [FiniteDimensional L W] in
/-- The regular stable orbital values contain the regular non-elliptic vanishing. -/
theorem HasRegularStableOrbitalValues.nonEllipticVanishing {μ : Measure G₁} {f : G → ℂ}
    (hf : HasRegularStableOrbitalValues D C ρ μ f) : HasRegularNonEllipticVanishing D C μ f :=
  fun γ hγ hne M => (hf γ hγ M).1 hne

end Values

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The regular case of Kottwitz's Lemma 3.1: every centrally covariant signed
pseudo-coefficient of a packet member has the stable orbital values at every regular
semisimple point. -/
def HarrisRegularPseudoCoefficientStableOrbitalStatement [FiniteDimensional L W] : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  IsIrreducibleCoefficient D ρ →
  ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
  ∀ μ : Measure G₁, IsHaarMeasure μ →
  ∀ (P₀ : RealRepresentation.{u,v,w,h} D C) (f : TestFunction σ χ),
    IsPacketMember D C ρ μ χ P₀ → IsCentrallyCovariant D f →
    HasSignedPseudoCoefficientTraces D C ρ μ P₀ f →
    HasRegularStableOrbitalValues D C ρ μ f.toFun

/-- The regular case is a consequence of the full lemma, since regular semisimple
points are semisimple. -/
theorem harrisRegularPseudoCoefficientStableOrbital_of_full [FiniteDimensional L W]
    (h : HarrisPseudoCoefficientStableOrbitalStatement.{u,v,w,a,h} D C ρ) :
    HarrisRegularPseudoCoefficientStableOrbitalStatement.{u,v,w,a,h} D C ρ := by
  let _ : Module.Finite ℚ A := D.finite_rat
  intro hρ χ hχ μ hμ P₀ f hP₀ hcov htr γ hγ M
  exact (h hρ χ hχ μ hμ P₀ f hP₀ hcov htr γ hγ.isSemisimple M).2

/-- The elliptic part of the passage from regular to all semisimple points
(Shelstad's Lemma 2.9.3): a test function with Kottwitz's stable orbital values at
every regular semisimple point has Kottwitz's elliptic value at every elliptic
semisimple point. -/
def HarrisStableOrbitalEllipticLimitStatement [FiniteDimensional L W] : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ f : TestFunction σ χ, HasRegularStableOrbitalValues D C ρ μ f.toFun →
    ∀ γ : G, IsSemisimple D C γ →
    ∀ (e : IsElliptic D C γ) (M : StableClassMeasures D C μ γ),
      stableOrbitalIntegral D C M f.toFun =
        compactFormSign D C γ * LinearMap.trace ℂ (ℂ ⊗[L] W) (D.coefficientRepresentation ρ γ) /
          (((M.compactForm e).measure Set.univ).toReal : ℂ)

/-- The vanishing at non-elliptic semisimple points: a test function whose stable
orbital integrals vanish at every non-elliptic regular semisimple point has vanishing
stable orbital integrals at every non-elliptic semisimple point. -/
def HarrisStableOrbitalNonEllipticVanishingStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ f : TestFunction σ χ, HasRegularNonEllipticVanishing D C μ f.toFun →
    ∀ γ : G, IsSemisimple D C γ → ¬ IsElliptic D C γ →
    ∀ M : StableClassMeasures D C μ γ, stableOrbitalIntegral D C M f.toFun = 0

/-- The regular case, the elliptic limit and the non-elliptic vanishing together imply
Kottwitz's Lemma 3.1 for the Harris group. -/
def HarrisPseudoCoefficientStableOrbitalReductionStatement [FiniteDimensional L W] : Prop :=
  HarrisRegularPseudoCoefficientStableOrbitalStatement.{u,v,w,a,h} D C ρ →
  HarrisStableOrbitalEllipticLimitStatement D C ρ →
  HarrisStableOrbitalNonEllipticVanishingStatement D C →
  HarrisPseudoCoefficientStableOrbitalStatement.{u,v,w,a,h} D C ρ

theorem harrisPseudoCoefficientStableOrbitalReduction [FiniteDimensional L W] :
    HarrisPseudoCoefficientStableOrbitalReductionStatement.{u,v,w,a,h} D C ρ := by
  intro hreg hell hne
  let _ : Module.Finite ℚ A := D.finite_rat
  intro hρ χ hχ μ hμ P₀ f hP₀ hcov htr
  have hr : HasRegularStableOrbitalValues D C ρ μ f.toFun :=
    hreg hρ χ hχ μ hμ P₀ f hP₀ hcov htr
  refine hasStableOrbitalValues_of_hasStableOrbitalValuesAt D C ρ f fun γ hγ M => ⟨?_, ?_⟩
  · exact fun hγe => hne χ μ hμ f
      (HasRegularStableOrbitalValues.nonEllipticVanishing D C ρ hr) γ hγ hγe M
  · exact fun e => hell χ μ hμ f hr γ hγ e M

end Langlands.Shimura.KottwitzReal
