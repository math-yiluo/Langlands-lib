import Langlands.Endoscopy.GenericIntertwining.StandardRegular
import Langlands.Representation.Plancherel.RationalImageComplexExponential
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-! # Exponential lines for continued operators -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.UnramifiedOperatorFamily

universe u v w

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [TopologicalSpace (rationalPoints H)]
    {hp : Continuous (rationalValuationImageProjection H)}

set_option quotPrecheck false
local notation "𝕏" => unramifiedCharacters (fun ψ => (rationalNormCharacters H ψ).toMul)

/-- A translate of a complex one-parameter subgroup of the unramified
torus, using the logarithm on the discrete valuation image. -/
structure TorusLine (hp : Continuous (rationalValuationImageProjection H)) where
  start : 𝕏
  direction : rationalImageComplexFunctionals H

namespace TorusLine

variable (Y : TorusLine hp)

def point (z : ℂ) : 𝕏 :=
  Y.start * rationalImageUnramifiedEquiv H hp (rationalImageComplexCharacter H (z • Y.direction))

@[simp] theorem point_zero : Y.point 0 = Y.start := by
  simp [point]

/-- Require the line through `x` at zero to pass through `y` at one. -/
def join (hp : Continuous (rationalValuationImageProjection H))
    (hH : IsConnectedReductive H) (x y : 𝕏) : TorusLine hp :=
  ⟨x, rationalImageComplexLift H hH ((rationalImageUnramifiedEquiv H hp).symm (x⁻¹ * y))⟩

@[simp] theorem join_zero (hH : IsConnectedReductive H) (x y : 𝕏) :
    (join hp hH x y).point 0 = x := (join hp hH x y).point_zero

@[simp] theorem join_one (hH : IsConnectedReductive H) (x y : 𝕏) :
    (join hp hH x y).point 1 = y := by
  simp [point, join]

theorem eval (g : rationalPoints H) (z : ℂ) :
    ((Y.point z).val g : ℂ) = (Y.start.val g : ℂ) * Complex.exp
      (-(z * Y.direction (Additive.ofMul (rationalValuationImageProjection H g))) *
        (Real.log (LocalField.residueCardinality F : ℝ) : ℂ)) := rfl

/-- Regular scalar functions restrict to entire functions. -/
theorem regular_analytic (b : unramifiedRegularFunctions (fun ψ => (rationalNormCharacters H ψ).toMul)) :
    AnalyticOnNhd ℂ (fun z => b.val (Y.point z)) Set.univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  apply Differentiable.differentiableOn
  refine Algebra.adjoin_induction (p := fun f _ => Differentiable ℂ (fun z => f (Y.point z)))
    ?_ ?_ ?_ ?_ b.property
  · rintro _ ⟨g, rfl⟩
    simp only [unramifiedEvaluation, Y.eval]
    have hi : Differentiable ℂ (fun z : ℂ => z) := differentiable_id
    exact (differentiable_const _).mul
      (((hi.mul (differentiable_const _)).neg.mul (differentiable_const _)).cexp)
  · intro c
    exact differentiable_const _
  · exact fun _ _ _ _ hx hy => hx.add hy
  · exact fun _ _ _ _ hx hy => hx.mul hy

/-- A nonzero value at one point rules out accumulation of zeros at any
parameter, including parameters where the denominator itself vanishes. -/
theorem eventually_ne_zero
    (b : unramifiedRegularFunctions (fun ψ => (rationalNormCharacters H ψ).toMul))
    {t : ℂ} (ht : b.val (Y.point t) ≠ 0) (s : ℂ) :
    ∀ᶠ z in 𝓝[≠] s, b.val (Y.point z) ≠ 0 := by
  by_contra h
  have hf : ∃ᶠ z in 𝓝[≠] s, b.val (Y.point z) = 0 := h
  have he := (Y.regular_analytic b).eq_of_frequently_eq (g := fun _ => (0 : ℂ))
    analyticOnNhd_const hf
  exact ht (congrFun he t)

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    {D : Set (unramifiedCharacters (fun ψ => (rationalNormCharacters H ψ).toMul))}
    {A : D → V →ₗ[ℂ] W}
    (p : RationalOperatorContinuationData (ν := fun ψ => (rationalNormCharacters H ψ).toMul) D A)

/-- Evaluate a polynomial numerator by a varying dual family. Only scalar
meromorphicity on each fixed vector is required. -/
theorem numerator_meromorphic (v : V) {U : Set ℂ} (Λ : ℂ → Module.Dual ℂ W)
    (hΛ : ∀ w, MeromorphicOn (fun z => Λ z w) U) :
    MeromorphicOn (fun z => Λ z (p.numerator (Y.point z) v)) U := by
  obtain ⟨n, b, w, h⟩ := p.polynomial v
  have he (z : ℂ) : Λ z (p.numerator (Y.point z) v) =
      ∑ j, (b j).val (Y.point z) * Λ z (w j) := by
    have hv : p.numerator (Y.point z) v = ∑ j, (b j).val (Y.point z) • w j :=
      h ⟨Y.point z, Set.mem_univ _⟩
    rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul]
  simp_rw [he]
  apply MeromorphicOn.fun_sum
  intro j _ s hs
  exact ((Y.regular_analytic (b j)).meromorphicOn s (Set.mem_univ _)).mul (hΛ (w j) s hs)

/-- If the line meets the regular locus, the evaluation of the continued
operator is meromorphic with arbitrary values at denominator zeros. -/
theorem test_meromorphic {t : ℂ} (ht : Y.point t ∈ p.regularRegion)
    (v : V) {U : Set ℂ} (Λ : ℂ → Module.Dual ℂ W)
    (hΛ : ∀ w, MeromorphicOn (fun z => Λ z w) U)
    (f : ℂ → ℂ) (hf : ∀ z (hz : Y.point z ∈ p.regularRegion),
      f z = Λ z (p.continuedOperator ⟨Y.point z, hz⟩ v)) : MeromorphicOn f U := by
  intro s hs
  have hnum := Y.numerator_meromorphic p v Λ hΛ s hs
  have hden := (Y.regular_analytic p.denominator).meromorphicOn s (Set.mem_univ _)
  apply (hden.inv.mul hnum).congr
  filter_upwards [Y.eventually_ne_zero p.denominator (t := t) ht s] with z hz
  rw [hf z hz]
  simp only [RationalOperatorContinuationData.continuedOperator, LinearMap.smul_apply,
    map_smul, smul_eq_mul, Pi.mul_apply, Pi.inv_apply]

end TorusLine
end General

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
open Plancherel Plancherel.ActualCommonLeviV3
open Aubert.General Induction DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor UnramifiedOperatorFamily
open CompactInduction

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

open StandardIntertwining DynamicCommonLeviPresentationComparison DynamicCommonLeviStructuralComparison
open DynamicCommonLeviPresentationReduction DynamicCommonLeviPresentations
open Langlands.GroupScheme.MatrixRepresentation

attribute [local instance]
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {s t e : cocharacterLattice S}

open ClassicalTable SignedPermutation HarmonicAnalysis

namespace CompactModel.ContinuedStep

variable {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {P : Positions i s t e χ ψ ξ a.rep b.rep} {A : SmoothRep.{0,u,v} ℂ (levi ψ)}

variable (Z : C.ContinuedStep a b P A)
    (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous ψ))

/-- One simultaneous regular value gives regularity in every punctured germ. -/
theorem eventually_regular {t₀ : ℂ} (ht : Y.point t₀ ∈ Z.regular) (s₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] s₀, Y.point z ∈ Z.regular := by
  exact ((Y.eventually_ne_zero Z.left.presentation.denominator (t := t₀) ht.1.1 s₀).and
    (Y.eventually_ne_zero Z.right.presentation.denominator (t := t₀) ht.1.2 s₀)).and
    (Y.eventually_ne_zero Z.outer.presentation.denominator (t := t₀) ht.2 s₀)

/-- From any character, take a line through the common initial domain. -/
theorem exists_line (x : unramifiedCharacters (normCharacters ψ)) :
    ∃ L : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous ψ),
      L.point 0 = x ∧ L.point 1 ∈ Z.initial ∧
        ∀ s₀ : ℂ, ∀ᶠ z in 𝓝[≠] s₀, L.point z ∈ Z.regular := by
  obtain ⟨y, hy⟩ := Z.hasPoint
  have hp := DynamicOppositeCanonicalScalar.parameterProjection_continuous ψ
  have hH := parameterScheme_isConnectedReductive ψ C.level.reductive
  let L := TorusLine.join hp hH x y
  have h : L.point 1 ∈ Z.initial := (TorusLine.join_one (hp := hp) hH x y).symm ▸ hy
  exact ⟨L, L.point_zero, h, Z.eventually_regular L (t₀ := 1) (Z.initial_regular h)⟩

end CompactModel.ContinuedStep

end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
