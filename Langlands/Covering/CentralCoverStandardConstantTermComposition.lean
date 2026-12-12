import Langlands.Analysis.SmoothIntervalParameterIntegral
import Langlands.Covering.CentralCoverHarishChandraComponents
import Langlands.Global.AdelicConstantTermComposition
import Mathlib.Analysis.Complex.Tietze

/-! # Composition of standard constant terms on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped BigOperators CategoryTheory.MonObj Classical ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm StandardParabolicFamily WeightedSiegel ConstantTermComposition
  HarishChandraDecomposition LeftCosetSpace

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  (j : CoverStandardRadicalLifts 𝓕 π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "U[" J "]" => standardUnipotent 𝓕.i 𝓕.ν (Subtype.val J)
local notation "V[" J "]" => adelicPoints F G U[J]
local notation "Γ[" J "]" => AdelicSubgroupPoints.rationalSubgroup F G U[J]
local notation "X[" J "]" => AdelicSubgroupPoints.RationalQuotient F G U[J]
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "ΓP" => parabolicPrincipalSubgroup F p₀
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)
local notation "closed[" J "]" => isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν (Subtype.val J)
local notation "ν[" J "]" => normalizedRationalQuotientHaarMeasure F G U[J] (hclosed := closed[J])

private theorem lift_rational_mem (J : Idx) (w : Γ[J]) : j.lift J w.val ∈ Λ := by
  have hw : w.val.val ∈ ΓP := by
    rw [parabolicPrincipalSubgroup_eq_minimalParabolicImage F 𝓕.i 𝓕.ν]
    exact rationalSubgroup_standardUnipotent_le F G 𝓕.i 𝓕.ν (hG := 𝓕.connectedReductive)
      (hi := 𝓕.maximalSplit) (hν := 𝓕.generic) J.1 J.2 w.val w.property
  exact ⟨⟨w.val.val, hw⟩, (j.isLift J).rational w.val (parabolicPrincipalSubgroup_le F p₀ hw) |>.symm⟩

private def quotientIntegrand (J : Idx) {f : E → ℂ} (hf : IsLeftInvariantUnder Λ f) (x : E) :
    X[J] → ℂ :=
  LeftCosetSpace.lift Γ[J] (fun u => f (j.lift J u * x)) fun r u => by
    change f (j.lift J (r.val * u) * x) = _
    rw [map_mul, mul_assoc]
    exact hf _ (j.lift_rational_mem J r) _

private theorem continuous_quotientIntegrand_uncurry (J : Idx) {f : E → ℂ}
    (hf : IsLeftInvariantUnder Λ f) (hc : Continuous f) :
    Continuous (fun x : E × X[J] => j.quotientIntegrand J hf x.1 x.2) := by
  rw [← (IsOpenQuotientMap.id.prodMap (LeftCosetSpace.isOpenQuotientMap_mk Γ[J])).continuous_comp_iff]
  exact hc.comp (((j.isLift J).continuous.comp continuous_snd).mul continuous_fst)

private theorem constantTerm_eq_integral_lift (J : Idx) {f : E → ℂ}
    (hf : IsLeftInvariantUnder Λ f) (x : E) :
    j.constantTerm J f x = ∫ y, j.quotientIntegrand J hf x y ∂ν[J] := by
  unfold constantTerm coverQuotientConstantTerm
  exact integral_congr_ae (Eventually.of_forall fun y =>
    congrArg (j.quotientIntegrand J hf x) (Quotient.out_eq y))

/-- Continuity of the constant term on the compact standard radical quotient. -/
theorem continuous_constantTerm (J : Idx) {f : E → ℂ} (hc : Continuous f) (hf : IsLeftInvariantUnder Λ f) :
    Continuous (j.constantTerm J f) := by
  let : IsClosed (V[J] : Set A) := closed[J]
  let : CompactSpace X[J] := compactSpace_standardUnipotent F G 𝓕.i 𝓕.ν
    𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic J.1 J.2
  let : BorelSpace X[J] := rationalQuotientBorelSpace F G U[J]
  let : IsProbabilityMeasure ν[J] := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U[J]
  have hu := j.continuous_quotientIntegrand_uncurry J hf hc
  let C (x : E) : C(X[J], ℂ) := ⟨j.quotientIntegrand J hf x, hu.comp (continuous_const.prodMk continuous_id)⟩
  have hC : Continuous C := ContinuousMap.continuous_of_continuous_uncurry C hu
  have heq : j.constantTerm J f = (Langlands.Analysis.compactContinuousIntegralCLM ν[J]) ∘ C :=
    funext (j.constantTerm_eq_integral_lift J hf)
  rw [heq]
  exact (Langlands.Analysis.compactContinuousIntegralCLM ν[J]).continuous.comp hC

include hπ hσ in
theorem constantTerm_invariant (J : Idx) {f : E → ℂ} (hf : Measurable f) (hΛ : IsLeftInvariantUnder Λ f) :
    IsLeftInvariantUnder Λ (j.constantTerm J f) ∧
      IsLeftInvariantUnder (j.lift J).range (j.constantTerm J f) := by
  have heq := coverStandardConstantTermBridge hσ 𝓕.i 𝓕.ν hπ 𝓕.connectedReductive
    𝓕.maximalSplit 𝓕.generic J.1 J.2 _ (j.isLift J) f hf hΛ
  obtain ⟨_, _, _, hInv⟩ := coverStandardConstantTermOperator 𝓕.i 𝓕.ν hπ hσ
    𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic J.1 J.2 _ (j.isLift J)
    (fun _ => 1) measurable_const (fun _ _ _ => rfl) (fun _ _ => rfl)
  unfold constantTerm
  rw [← heq]
  exact hInv f

private theorem rational_val_mem (J : Idx) (w : V[J])
    (hw : w.val ∈ AdelicGroupPoints.rationalSubgroup F G) : w ∈ Γ[J] := by
  obtain ⟨q, hq⟩ := hw
  let u := Standard.unipotentHom 𝓕.i 𝓕.ν J.1
  have hw' : AdelicGroupPoints.rational F G q ∈ adelicPoints F G (SubgroupFunctor.range u) := by
    rw [← standardUnipotent_eq_range F G 𝓕.i 𝓕.ν J.1, hq]
    exact w.property
  have hqr := (rational_mem_adelicPoints_range_iff
    (Standard.isClosedSubgroup_unipotentHom 𝓕.i 𝓕.ν J.1) q).mp hw'
  have hqU : q ∈ AdelicSubgroupPoints.rationalPoints F G U[J] := by
    rw [standardUnipotent_eq_range F G 𝓕.i 𝓕.ν J.1]
    exact hqr
  exact ⟨⟨q, hqU⟩, Subtype.ext hq⟩

private theorem quotientInclusion_injective (J : Idx) :
    Function.Injective (quotientInclusion F G U[J]) := by
  intro x y heq
  obtain ⟨u, rfl⟩ := LeftCosetSpace.mk_surjective Γ[J] x
  obtain ⟨v, rfl⟩ := LeftCosetSpace.mk_surjective Γ[J] y
  rw [quotientInclusion_mk, quotientInclusion_mk, LeftCosetSpace.mk_eq_mk_iff] at heq
  rw [LeftCosetSpace.mk_eq_mk_iff]
  exact rational_val_mem J (v * u⁻¹) heq

open Langlands.Automorphic.GroupSchemeFunctions

private theorem exists_linear_representative (J : Idx) {f : E → ℂ} (hf : Continuous f)
    (hΛ : IsLeftInvariantUnder Λ f) (x : E) :
    ∃ φ : ContinuousRationalFunctions F G, ∀ u : V[J],
      evaluate F G φ u.val = f (j.lift J u * x) := by
  let : CompactSpace X[J] := compactSpace_standardUnipotent F G 𝓕.i 𝓕.ν
    𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic J.1 J.2
  let d : X[J] → AdelicGroupPoints.RationalQuotient F G := quotientInclusion F G U[J]
  have hd : Topology.IsClosedEmbedding d :=
    (continuous_quotientInclusion F G U[J]).isClosedEmbedding (quotientInclusion_injective J)
  have hfc : Continuous (j.quotientIntegrand J hΛ x) :=
    (j.continuous_quotientIntegrand_uncurry J hΛ hf).comp (continuous_const.prodMk continuous_id)
  let F₀ : C(X[J], ℂ) := ⟨j.quotientIntegrand J hΛ x, hfc⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension hd F₀
  exact ⟨continuousQuotientLinearEquiv F G g, fun u =>
    DFunLike.congr_fun hg (LeftCosetSpace.mk Γ[J] u)⟩

private theorem linear_constantTerm_eq_integral (J : Idx) (φ : A → ℂ) (x : A) :
    𝓕.constantTerm J φ x = ∫ y : X[J], φ ((Quotient.out y : V[J]).val * x) ∂ν[J] := by
  let : IsClosed (adelicPoints F G (SubgroupFunctor.range (𝓕.iU J ≫ 𝓕.p J)) : Set A) :=
    isClosed_adelicPoints_range F G (𝓕.iU J ≫ 𝓕.p J)
  let : IsClosed (V[J] : Set A) := closed[J]
  exact FoldConstantTermBridge.average_congr (𝓕.range_radical_eq_standardUnipotent J) φ x

private theorem compare_constantTerm (J : Idx) (f : E → ℂ) (φ : A → ℂ) (x : E) (g : A)
    (h : ∀ a : V[J], f (j.lift J a * x) = φ (a.val * g)) :
    j.constantTerm J f x = 𝓕.constantTerm J φ g := by
  have heq : j.constantTerm J f x = ∫ y : X[J], φ ((Quotient.out y : V[J]).val * g) ∂ν[J] :=
    integral_congr_ae (Eventually.of_forall fun y => h (Quotient.out y))
  exact heq.trans (linear_constantTerm_eq_integral J φ g).symm

private theorem lift_mul_of_compatible {H B C : Type*} [Group H] [Group B] [Group C]
    (l : H →* E) (iB : B →* H) (iC : C →* H) (lB : B →* E) (lC : C →* E)
    (hB : l.comp iB = lB) (hC : l.comp iC = lC) (b : B) (c : C) (x : E) :
    l (iB b * iC c) * x = lB b * (lC c * x) := by
  have hb : l (iB b) = lB b := DFunLike.congr_fun hB b
  have hc : l (iC c) = lC c := DFunLike.congr_fun hC c
  rw [map_mul, hb, hc, mul_assoc]

private theorem compare_quotientAverages {U V W : SubgroupFunctor G}
    [hU : IsClosed (adelicPoints F G U : Set A)] [hV : IsClosed (adelicPoints F G V : Set A)]
    (lU : adelicPoints F G U →* E) (lV : adelicPoints F G V →* E)
    (lW : adelicPoints F G W →* E) (hUW : U ≤ W) (hVW : V ≤ W)
    (h₁ : lW.comp (adelicInclusion F G hUW) = lU)
    (h₂ : lW.comp (adelicInclusion F G hVW) = lV)
    (f : E → ℂ) (x : E) (φ : A → ℂ) (hφ : ∀ u : adelicPoints F G W, φ u.val = f (lW u * x)) :
    coverQuotientConstantTerm hU lU (coverQuotientConstantTerm hV lV f) x =
      average U (average V φ) 1 := by
  let iU := adelicInclusion F G hUW
  let iV := adelicInclusion F G hVW
  unfold coverQuotientConstantTerm ConstantTermComposition.average
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let u : adelicPoints F G U := Quotient.out y
  change (∫ z, f (lV (Quotient.out z) * (lU u * x)) ∂normalizedRationalQuotientHaarMeasure F G V) =
    ∫ z, φ ((Quotient.out z : adelicPoints F G V).val * (u.val * 1))
      ∂normalizedRationalQuotientHaarMeasure F G V
  simp only [mul_one]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  let v : adelicPoints F G V := Quotient.out z
  change f (lV v * (lU u * x)) = φ (v.val * u.val)
  have hl := lift_mul_of_compatible lW iV iU lV lU h₂ h₁ v u x
  exact (congrArg f hl.symm).trans (hφ (iV v * iU u)).symm

include hπ in
private theorem compare_composedConstantTerm (I R Q : Idx) (hRI : U[R] ≤ U[I]) (hQI : U[Q] ≤ U[I])
    (f : E → ℂ) (x : E) (φ : A → ℂ) (hφ : ∀ u : V[I], φ u.val = f (j.lift I u * x)) :
    j.constantTerm R (j.constantTerm Q f) x = 𝓕.constantTerm R (𝓕.constantTerm Q φ) 1 := by
  let : IsClosed (V[R] : Set A) := closed[R]
  let : IsClosed (V[Q] : Set A) := closed[Q]
  have hjR := j.lift_comp_adelicInclusion hπ hRI
  have hjQ := j.lift_comp_adelicInclusion hπ hQI
  have heq : 𝓕.constantTerm Q φ = average U[Q] φ :=
    funext (linear_constantTerm_eq_integral Q φ)
  calc
    _ = average U[R] (average U[Q] φ) 1 :=
      compare_quotientAverages (j.lift R) (j.lift Q) (j.lift I) hRI hQI hjR hjQ f x φ hφ
    _ = 𝓕.constantTerm R (average U[Q] φ) 1 := (linear_constantTerm_eq_integral R _ _).symm
    _ = _ := congrArg (fun g => 𝓕.constantTerm R g 1) heq.symm

private theorem standardUnipotent_le_of_le {R Q : Idx} (h : R ≤ Q) : U[Q] ≤ U[R] := by
  rw [← 𝓕.range_radical_eq_standardUnipotent Q, ← 𝓕.range_radical_eq_standardUnipotent R]
  exact 𝓕.radical_le_of_le h

/-- Composition of two standard constant terms on the covering is the
constant term of the intersection index. -/
def CoverStandardConstantTermCompositionStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  IsFiniteCentralCovering π → IsRationalLift π σ →
    ∀ (R Q : Idx) (f : E → ℂ), Continuous f → IsLeftInvariantUnder Λ f →
      j.constantTerm R (j.constantTerm Q f) = j.constantTerm (𝓕.interIndex R Q) f

theorem coverStandardConstantTermComposition : j.CoverStandardConstantTermCompositionStatement := by
  intro hπ _ R Q f hf hΛ
  let I := 𝓕.interIndex R Q
  have hRI := standardUnipotent_le_of_le (𝓕.interIndex_le_left R Q)
  have hQI := standardUnipotent_le_of_le (𝓕.interIndex_le_right R Q)
  funext x
  obtain ⟨φ, hφ⟩ := j.exists_linear_representative I hf hΛ x
  have hI : j.constantTerm I f x = 𝓕.constantTerm I (evaluate F G φ) 1 :=
    j.compare_constantTerm I f _ x 1 fun u => by rw [mul_one, hφ]
  calc
    _ = 𝓕.constantTerm R (𝓕.constantTerm Q (evaluate F G φ)) 1 :=
      j.compare_composedConstantTerm hπ I R Q hRI hQI f x _ hφ
    _ = 𝓕.constantTerm I (evaluate F G φ) 1 := congrFun (𝓕.constantTerm_constantTerm R Q φ) 1
    _ = _ := hI.symm

private theorem integrable_constantTerm_integrand (J : Idx) {f : E → ℂ}
    (hf : Continuous f) (hΛ : IsLeftInvariantUnder Λ f) (x : E) :
    Integrable (fun y : X[J] => f (j.lift J (Quotient.out y) * x)) ν[J] := by
  let : IsClosed (V[J] : Set A) := closed[J]
  let : CompactSpace X[J] := compactSpace_standardUnipotent F G 𝓕.i 𝓕.ν
    𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic J.1 J.2
  let : BorelSpace X[J] := rationalQuotientBorelSpace F G U[J]
  let : IsProbabilityMeasure ν[J] := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U[J]
  have heq : (fun y : X[J] => f (j.lift J (Quotient.out y) * x)) = j.quotientIntegrand J hΛ x :=
    funext fun y => congrArg (j.quotientIntegrand J hΛ x) (Quotient.out_eq y)
  have hc : Continuous (j.quotientIntegrand J hΛ x) :=
    (j.continuous_quotientIntegrand_uncurry J hΛ hf).comp (continuous_const.prodMk continuous_id)
  rw [heq]
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hπ hσ in
/-- Taking the constant term of a folded component intersects each summand's
index with the new index. -/
theorem constantTerm_foldedComponent (Q : Idx) (P : Finset (characterLattice 𝓕.T))
    {f : E → ℂ} (hf : Continuous f) (hΛ : IsLeftInvariantUnder Λ f) :
    j.constantTerm Q (j.foldedComponent hσ P f) =
      alternatingSum (fun S => j.constantTerm (𝓕.interIndex Q (𝓕.finsetIndex S)) f) P := by
  have hFold : j.foldedComponent hσ P f = alternatingSum (fun S => j.constantTerm (𝓕.finsetIndex S) f) P := by
    unfold foldedComponent
    simp_rw [j.foldedConstantTerm_eq_constantTerm hπ hσ _ hf.measurable hΛ]
  rw [hFold]
  simp_rw [← j.coverStandardConstantTermComposition hπ hσ Q _ f hf hΛ]
  funext x
  let g (S : Finset (characterLattice 𝓕.T)) := j.constantTerm (𝓕.finsetIndex S) f
  let c (S : Finset (characterLattice 𝓕.T)) := (-1 : ℂ) ^ (P \ S).card
  have hint (S : Finset (characterLattice 𝓕.T)) :
      Integrable (fun y : X[Q] => g S (j.lift Q (Quotient.out y) * x)) ν[Q] :=
    j.integrable_constantTerm_integrand Q (j.continuous_constantTerm (𝓕.finsetIndex S) hf hΛ)
      (j.constantTerm_invariant hπ hσ (𝓕.finsetIndex S) hf.measurable hΛ).1 x
  change (∫ y : X[Q], (∑ S ∈ P.powerset, c S • g S) (j.lift Q (Quotient.out y) * x) ∂ν[Q]) =
    (∑ S ∈ P.powerset, c S • j.constantTerm Q (g S)) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ (fun S _ => (hint S).const_mul _)]
  exact Finset.sum_congr rfl fun S _ => integral_const_mul _ _

/-- Relative cuspidality on the covering means vanishing of the constant
terms for all proper standard indices below the given index. -/
def IsCuspidalAlong (J : Idx) (f : E → ℂ) : Prop :=
  ∀ Q : Idx, Q < J → j.constantTerm Q f = 0

include hπ hσ in
theorem isCuspidalAlong_foldedComponent (P : Finset (characterLattice 𝓕.T))
    {f : E → ℂ} (hf : Continuous f) (hΛ : IsLeftInvariantUnder Λ f) :
    j.IsCuspidalAlong (𝓕.finsetIndex P) (j.foldedComponent hσ P f) := by
  intro Q hQ
  rw [j.constantTerm_foldedComponent hπ hσ Q P hf hΛ]
  obtain ⟨a, haP, haQ⟩ := Set.exists_of_ssubset hQ
  refine alternatingSum_eq_zero (Finset.mem_coe.mp haP.1) _ fun S _ => ?_
  congr 1
  apply Subtype.ext
  ext x
  change x ∈ Q.1 ∩ (↑(insert a S) ∩ simpleRelativeRoots 𝓕.i 𝓕.ν) ↔
    x ∈ Q.1 ∩ (↑S ∩ simpleRelativeRoots 𝓕.i 𝓕.ν)
  simp only [Set.mem_inter_iff, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
  constructor
  · rintro ⟨hxQ, rfl | hxS, hxΔ⟩
    · exact (haQ hxQ).elim
    · exact ⟨hxQ, hxS, hxΔ⟩
  · rintro ⟨hxQ, hxS, hxΔ⟩
    exact ⟨hxQ, Or.inr hxS, hxΔ⟩

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
