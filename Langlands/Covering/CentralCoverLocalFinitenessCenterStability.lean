import Langlands.Covering.CentralCoverConstantTermDifferentiation
import Langlands.Covering.CentralCoverConvolutionCenterCommutation
import Langlands.Covering.CentralCoverUniformGrowthClosed
import Langlands.Global.AdelicStandardConstantTermIntegral

/-! # Central stability of the covering local finiteness equations -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set
open scoped Classical CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints StandardConstantTerm
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "A" => AdelicEnvelopingAlgebra F G hsmooth
local notation "Z" => AdelicEnvelopingCenter F G hsmooth
local notation "act" => plotSmoothEnvelopingAction F G hsmooth hcalc
local notation "S" => InfinitePlotSmoothFunctions F G

section UniformGrowth

variable {σ : rationalSubgroup F G →* E}
  {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  {R : ℝ} {L : Subgroup E} (hL : IsFiniteLevelSubgroup π L)

local notation "V" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "value" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
local notation "smoothValue" =>
  UniformGrowthFrechetSpace.isSmoothFunction hsmooth hcalc rho π σ hN hrho R L hL

/-- Every archimedean enveloping derivative stays at the same growth exponent
and right level. -/
def UniformGrowthFrechetSpace.envelopingDerivative (D : A) (f : V) : V := by
  let g := coverEnvelopingValue hcalc (smoothValue f) D
  let F₀ : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L := f
  have hg := coverEnvelopingValue_smooth hcalc hπ (smoothValue f) D
  refine ⟨g, ?_, hg.1,
    coverEnvelopingValue_rightInvariant hcalc hπ (smoothValue f) D hL F₀.property.2.2.1, ?_⟩
  · intro y hy x
    simpa only [g, one_mul] using coverEnvelopingValue_left_covariant hcalc hπ
      (smoothValue f) D y 1 (fun z => by
        rw [one_mul]
        exact F₀.property.1 y hy z) x
  · obtain ⟨s, hs, hbound⟩ := F₀.property.2.2.2
    refine ⟨fun x => act D (s x), fun x => IsArchimedeanSlice.of_eventually_apply_infinite
      (coverEnvelopingValue_eventually_apply_infinite hcalc hπ (smoothValue f) D (hs x)),
      fun B => ?_⟩
    obtain ⟨C, hC⟩ := hbound (B * D)
    exact ⟨C, fun x => by simpa only [map_mul, Module.End.mul_apply] using hC x⟩

omit [LocallyOfFiniteType G.X.hom] in
theorem UniformGrowthFrechetSpace.toFun_envelopingDerivative (D : A) (f : V) :
    value (envelopingDerivative hπ hsmooth hcalc rho hN hrho hL D f) =
      coverEnvelopingValue hcalc (smoothValue f) D := rfl

end UniformGrowth

include hπ in
omit [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
/-- A finite linear equation between smooth covering functions and their left
translates is also an equation between their enveloping derivatives. -/
private theorem coverEnvelopingValue_of_finiteRelation {I : Type*} (J : Finset I)
    (f : I → E → ℂ) (hf : ∀ i, IsSmoothFunction π (f i))
    (a : I → E) (b : I → ℂ) (g : E → ℂ) (hg : IsSmoothFunction π g) (c : ℂ)
    (heq : ∀ x, ∑ i ∈ J, b i * f i (a i * x) = c * g x) (B : A) (x : E) :
    ∑ i ∈ J, b i * coverEnvelopingValue hcalc (hf i) B (a i * x) =
      c * coverEnvelopingValue hcalc hg B x := by
  obtain ⟨t, ht⟩ := hg.2.1 x
  choose s hs using fun i => (hf i).2.1 (a i * x)
  have hleft (i : I) : IsArchimedeanSlice π (fun y => f i (a i * y)) x (s i).val := by
    filter_upwards [hs i] with y hy p hp
    simpa only [mul_assoc] using hy p hp
  have hsum (K : Finset I) : IsArchimedeanSlice π
      (∑ i ∈ K, b i • (fun y => f i (a i * y))) x (∑ i ∈ K, b i • s i : S).val := by
    induction K using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Eventually.of_forall fun _ _ _ => rfl
    | insert i K hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact ((hleft i).smul (b i)).add ih
  have H := hsum J
  have hfun : (∑ i ∈ J, b i • (fun y => f i (a i * y))) = c • g := by
    funext y
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heq y
  rw [hfun] at H
  have hscalar : IsArchimedeanSlice π (c • g) x (c • t : S).val := ht.smul c
  have h := plotSmoothEnvelopingAction_slice_eq hcalc hπ.isCoveringMap H hscalar B
  simp only [map_sum, map_smul, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul] at h
  have hval (i : I) := coverEnvelopingValue_of_slice hcalc hπ (hf i) B (hs i)
  simpa only [hval,
    coverEnvelopingValue_of_slice hcalc hπ hg B ht] using h

section Solutions

variable [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {iT : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  {Ua : simpleRelativeRoots iT ν → GroupScheme (Spec (CommRingCat.of F))}
  [∀ α, IsAffine (Ua α).X.left] {uMap : ∀ α, Ua α ⟶ G}
  [∀ α, IsClosedImmersion (uMap α).hom.hom.left]
  {t : simpleRelativeRoots iT ν → AdelicGroupPoints F T.toGrp} {r n : ℕ}
  {z : Fin r → AdelicGroupPoints F T.toGrp} {W : TopologicalSpace.Opens (Fin n → ℂ)}
  {σ : rationalSubgroup F G →* E}
  (D : LocalFinitenessCoverData π σ iT ν uMap t z)
  (X : CoverLocalFinitenessData E (simpleRelativeRoots iT ν) r n W)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (R : ℝ) (L : Subgroup E)

local notation "V" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "value" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
local notation "sol" => X.solutions hπ D rho hN hrho hsmooth hcalc R L

/-- At any compact finite level, the covering convolution and translation
equations are stable under the archimedean enveloping center. -/
def CoverLocalFinitenessCenterStabilityStatement : Prop :=
  IsConnectedReductive G → IsMaximalSplitTorus iT → IsGenericCocharacter iT ν →
    X.IsAdmissible π → ∀ (hL : IsFiniteLevelSubgroup π L) (s : W) (f : V),
      f ∈ sol s → ∀ B : Z,
        UniformGrowthFrechetSpace.envelopingDerivative hπ hsmooth hcalc rho hN hrho hL B.val f ∈ sol s

set_option maxHeartbeats 800000 in
theorem coverLocalFinitenessCenterStability :
    CoverLocalFinitenessCenterStabilityStatement hπ hsmooth hcalc D X rho hN hrho R L := by
  intro hG hT hν hX hL s f hf B
  let φ := value f
  let hφ := UniformGrowthFrechetSpace.isSmoothFunction hsmooth hcalc rho π σ hN hrho R L hL f
  let ψ := coverEnvelopingValue hcalc hφ B.val
  change (∀ i x, ∑ k, X.b i k s * coverRightConvolution hπ (X.h i k) ψ x = X.c i s * ψ x) ∧
    (∀ α, IsCoverTranslationPolynomialSolution (D.a α) (X.D α s)
      (coverSubgroupConstantTerm (uMap α) (D.unipotentLift α) ψ)) ∧
    ∀ j, IsCoverTranslationPolynomialSolution (D.central j) (X.centralD j s) ψ
  refine ⟨fun i x => ?_, fun α => ?_, fun j => ?_⟩
  · let C (k : Fin (X.m i)) := coverRightConvolution hπ (X.h i k) φ
    choose hC hDeriv using fun k =>
      coverConvolutionCenterCommutation hπ hsmooth hcalc hG (X.h i k) φ (hX.1 i k) hφ
    have h := coverEnvelopingValue_of_finiteRelation hπ hsmooth hcalc Finset.univ C hC
      (fun _ => 1) (fun k => X.b i k s) φ hφ (X.c i s)
      (fun y => by simpa only [C, one_mul] using hf.1 i y) B.val x
    simpa only [one_mul, hDeriv] using h
  · let rad := SubgroupFunctor.range (uMap α)
    let hQ : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G rad) := by
      unfold rad
      rw [D.groupData.1 α]
      exact compactSpace_standardUnipotent F G iT ν hG hT hν _ Set.sdiff_subset
    let jU := D.unipotentLift α
    have hRat (a : AdelicSubgroupPoints.rationalSubgroup F G rad) (x : E) :
        φ (jU a.val * x) = φ x := by
      have ha : a.val.val ∈ rationalSubgroup F G := by
        obtain ⟨b, hb⟩ := a.property
        exact ⟨b.val, congrArg Subtype.val hb⟩
      rw [(D.isUnipotentLift α).rational a.val ha]
      exact (f : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.1 _ ⟨_, rfl⟩ x
    obtain ⟨hC, hDeriv, _⟩ := coverConstantTermDifferentiation F G (Ua α) (uMap α)
      hQ E π d hsmooth hcalc hπ jU (D.isUnipotentLift α).continuous φ hφ hRat
    intro x
    have h := coverEnvelopingValue_of_finiteRelation hπ hsmooth hcalc
      (Finset.range ((X.D α s).natDegree + 1)) (fun _ => coverSubgroupConstantTerm (uMap α) jU φ)
      (fun _ => hC) (fun k => D.a α ^ k) (fun k => (X.D α s).coeff k)
      _ hC 0 (fun y => by simpa only [zero_mul] using hf.2.1 α y) B.val x
    simpa only [zero_mul, hDeriv, jU] using h
  · intro x
    have h := coverEnvelopingValue_of_finiteRelation hπ hsmooth hcalc
      (Finset.range ((X.centralD j s).natDegree + 1)) (fun _ => φ) (fun _ => hφ)
      (fun k => D.central j ^ k) (fun k => (X.centralD j s).coeff k)
      φ hφ 0 (fun y => by simpa only [zero_mul] using hf.2.2 j y) B.val x
    simpa only [zero_mul] using h

end Solutions

end Langlands.Covering.CentralCover
