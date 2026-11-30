import Langlands.Global.AdelicStandardEisensteinTruncationL2Reduction
import Langlands.Global.AdelicEisensteinContinuationReduction
import Langlands.Global.AdelicEisensteinAnalyticSystemReduction
import Langlands.Global.AdelicLocalFinitenessProof
import Langlands.Global.AdelicEisensteinSystemDominationProof
import Langlands.Analysis.Meromorphic.ContinuationPrincipleHolomorphicProof

/-! # Locally uniform square integrability of truncated standard Eisenstein families

For a maximal compact subgroup `K` of `G(𝔸)` satisfying the Iwasawa conditions for the minimal
parabolic and for one standard parabolic `P`, this module proves the joint measurability and the
uniform `L²` bound, on compact sets of imaginary parameters, of the norm-one truncations of a
holomorphic finite combination of Eisenstein series induced from `P`.

* `NormOneTruncationStandardEisensteinFamilyL2Statement`: the proposition.
* `normOneTruncationStandardEisensteinFamilyL2`: the proof of the proposition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (J : ArthurTruncation.StandardIndex hG hi ν)
  (hKP : IsIwasawaCompact (Standard.parabolicHom i ν J.roots) K)

local notation "Pstd" => Standard.parabolicScheme i ν J.roots
local notation "pstd" => Standard.parabolicHom i ν J.roots
local notation "lstd" => Standard.leviToParabolic i ν J.roots
local notation "Ustd" => Standard.unipotentToParabolic i ν J.roots
local notation "Λ" => ComplexCharacterParameter F Pstd
local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Q₁" => NormOneRationalQuotient F G

/-- **Joint measurability and uniform `L²` bounds of truncated holomorphic families of
Eisenstein series (Arthur 2005, Proposition 13.2 (b), applied to Lapid 2011, §2).**

Let `ν` be a generic cocharacter, `D` relative root reflection data, and `K` a maximal compact
subgroup of `G(𝔸)` with `P₀(𝔸) K = G(𝔸)` for the minimal parabolic (`hK₀`) and `P(𝔸) K = G(𝔸)`
for the standard parabolic `P` of index `J` (`hKP`); the restriction of real characters from
`P₀` to the torus is bijective (`hρ`). For every closed matrix realization `rho` with smoothness
and differential data `hsmooth`, `hcalc`, let `v_l` be finitely many square-integrable inducing
forms on `P`, `b_l` entire scalar coefficients, and `E` a function of the parameter such that
for every adelic point `g` the scalar function `λ ↦ E(λ)(g)` is meromorphic on the whole
parameter space in complex linear coordinates with the common open dense holomorphy domain
`DE` (`IsMeromorphicInCoordinatesOn`), and `E` equals `∑_l b_l(λ) E_P(v_l, λ)` on a standard
regular chamber. For every compact set `C` of real coordinates `x` with `i e(x) ∈ DE` there
is a threshold `c₀` such that for every truncation parameter `T` with `c₀ < β(T)` for all simple
relative roots `β`, the function `(x, q) ↦ Λ^T E(i e(x))(q)` is almost everywhere strongly
measurable on `C × G(F) \ G(𝔸)¹`, and there is `B` with `Λ^T E(i e(x))` square integrable of
squared norm at most `B` for all `x ∈ C`. The quotient carries the measure induced by the
supplied Haar measure `μ₁` of `G(𝔸)¹`, and `B` may depend on `T`. -/
def NormOneTruncationStandardEisensteinFamilyL2Statement : Prop :=
  IsGenericCocharacter i ν → IsMaximalCompactSubgroup F G K →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∀ (μ₁ : Measure A₁), μ₁.IsHaarMeasure →
  ∀ (q : ℕ) (v : Fin q → A → ℂ) (b : Fin q → Λ → ℂ) (E : Λ → A → ℂ) (DE : Set Λ),
    (∀ l, IsSquareIntegrableInducedForm K hKP.isCompact rho hsmooth hcalc pstd Ustd lstd (v l)) →
    (∀ l, IsMeromorphicInCoordinatesOn (b l) univ) →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      E lam g = ∑ l, b l lam * hKP.eisensteinSeries (v l) lam g) →
  ∀ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F Pstd)
    (C : Set (Fin n → ℝ)), IsCompact C →
    (∀ x ∈ C, imaginaryParameter F Pstd (e x) ∈ DE) →
  let μQ : Measure Q₁ := LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
    (isDiscrete_rationalNormOneSubgroup F G) μ₁
  let ΛE (Tp : V T) (x : Fin n → ℝ) (q : Q₁) : ℂ :=
    normOneTruncation hG hi D hK₀ hρ Tp (fun g => E (imaginaryParameter F Pstd (e x)) g) q.out
  ∃ c₀ : ℝ, ∀ Tp : V T, (∀ β ∈ simpleRelativeRoots i ν, c₀ < eval T β Tp) →
    AEStronglyMeasurable (fun z : (Fin n → ℝ) × Q₁ => ΛE Tp z.1 z.2)
      ((volume.restrict C).prod μQ) ∧
    ∃ B : ℝ, ∀ x ∈ C, MemLp (ΛE Tp x) 2 μQ ∧ ∫ q, ‖ΛE Tp x q‖ ^ 2 ∂μQ ≤ B

/-- The truncations of a holomorphic standard Eisenstein family are jointly measurable and
uniformly square integrable on compact sets of imaginary parameters. The Fréchet-valued
meromorphic continuation of Eisenstein series (Bernstein–Lapid 2024, Theorem 2.3 (1)) is obtained
from the principle of meromorphic continuation applied to the analytic system of the Eisenstein
series, which is locally of finite type and dominated; it is the hypothesis of
`normOneTruncationStandardEisensteinFamilyL2OfContinuation`. -/
theorem normOneTruncationStandardEisensteinFamilyL2 :
    NormOneTruncationStandardEisensteinFamilyL2Statement hG hi D hK₀ hρ J hKP := by
  intro hν hKmax N d rho hsmooth hcalc hrho μ₁ hμ₁ q v b E DE hv hb hE hreg n e C hC hDE
  have hCont : EisensteinMeromorphicContinuationStatement.{0} :=
    eisensteinMeromorphicContinuation_of_analyticSystem
      Langlands.Analysis.Meromorphic.meromorphicContinuationHolomorphic
      (eisensteinAnalyticSystem_of_localFiniteness_of_domination uniformGrowthLocalFiniteness
        eisensteinSystemDomination.{0})
  exact normOneTruncationStandardEisensteinFamilyL2OfContinuation hG hi D hK₀ hρ J hKP
    hν hCont hKmax rho hsmooth hcalc hrho μ₁ hμ₁ q v b E DE
    hv hb hE hreg n e C hC hDE

end Langlands.Global
