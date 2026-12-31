import Langlands.Covering.KazhdanPatterson.KPTruncationCompactAverageStatement
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.AdelicInducedConvolutionSmooth
import Langlands.Global.AdelicParabolicConvolution
import Langlands.Global.AdelicWavePacketTruncationIntegral

noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurTruncation
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.EisensteinConstantTerm
  Langlands.Automorphic.GroupSchemeFunctions

namespace TruncationAverage
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
local notation "A" => AdelicGroupPoints F G
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] (m : Measure X) [IsFiniteMeasure m] (w : C(X, ℂ))
  {j : X → AdelicGroupPoints F G} (hj : Continuous j)
  {f : AdelicGroupPoints F G → ℂ} (hf : Continuous f)
  (hiF : ∀ r ∈ rationalSubgroup F G, ∀ x, f (r * x) = f x)

section
variable {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U.X.left]
  (u : U ⟶ G) [IsClosedImmersion u.hom.hom.left]
local notation "N" => SubgroupFunctor.range u
local notation "B" => AdelicSubgroupPoints.adelicPoints F G N
local notation "Γ" => AdelicSubgroupPoints.rationalSubgroup F G N
local notation "Q" => AdelicSubgroupPoints.RationalQuotient F G N
local notation "η" => AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G N

include hj hf hiF in
private theorem constant_average (hs : Smooth U.X.hom) (hc : ConnectedSpace U.X.left)
    (hu : IsUnipotent U) (x : A) :
    Continuous (fun k => subgroupConstantTerm F u f (x * j k)) ∧
    subgroupConstantTerm F u (fun y => ∫ k, w k * f (y * j k) ∂m) x =
      ∫ k, w k * subgroupConstantTerm F u f (x * j k) ∂m := by
  let : IsClosed (B : Set A) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G u
  let : CompactSpace Q := AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F u hs hc hu
  let : BorelSpace Q := AdelicSubgroupPoints.rationalQuotientBorelSpace F G N
  let : IsProbabilityMeasure η :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G N
  let H (k : X) : Q → ℂ := LeftCosetSpace.lift Γ
    (fun n : B => f (n.val * (x * j k))) (fun r n => by
      rw [Subgroup.coe_mul, mul_assoc]
      apply hiF
      exact rationalImage_le_rationalSubgroup u ((mem_rationalSubgroup_range_iff u _).mp r.property))
  have hH : Continuous (Function.uncurry H) := by
    rw [← (IsOpenQuotientMap.id.prodMap (LeftCosetSpace.isOpenQuotientMap_mk Γ)).continuous_comp_iff]
    change Continuous (fun p : X × B => f (p.2.val * (x * j p.1)))
    exact hf.comp ((continuous_subtype_val.comp continuous_snd).mul ((hj.comp continuous_fst).const_mul x))
  have hout (k : X) (q : Q) : H k q = f (q.out.val * (x * j k)) := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  have hval (k : X) : subgroupConstantTerm F u f (x * j k) = ∫ q, H k q ∂η :=
    integral_congr_ae (Filter.Eventually.of_forall fun q => (hout k q).symm)
  constructor
  · simpa only [hval, Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous («μ» := η) hH isCompact_univ)
  · have hint : Integrable (Function.uncurry fun k q => w k * H k q) (m.prod η) :=
      ((w.continuous.comp continuous_fst).mul hH).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change (∫ q : Q, ∫ k, w k * f (q.out.val * x * j k) ∂m ∂η) = _
    simp_rw [mul_assoc, ← hout, hval, ← integral_const_mul]
    exact (integral_integral_swap hint).symm
end

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

include hj hf hiF hν in
private theorem truncation_average (hk : ∀ k, j k ∈ K) (Tp : V T) (x : A) :
    Continuous (fun k => truncation hG hi D hK hρ Tp f (x * j k)) ∧
    truncation hG hi D hK hρ Tp (fun y => ∫ k, w k * f (y * j k) ∂m) x =
      ∫ k, w k * truncation hG hi D hK hρ Tp f (x * j k) ∂m := by
  classical
  let roots := simpleFinset ν hG hi
  let sign (S : Finset (characterLattice T)) := (-1 : ℂ) ^ (roots.card - S.card)
  let Q (S : Finset (characterLattice T)) :=
    ParabolicRationalCosets F (Standard.parabolicHom i ν (S : Set (characterLattice T)))
  let r (S : Finset (characterLattice T)) (c : Q S) : A := (c.out : rationalSubgroup F G).val * x
  let W (S : Finset (characterLattice T)) (c : Q S) :=
    ArthurRelative.tauHat hG hi ν D S (simpleRelativeRoots i ν) (height hi hK hρ (r S c) - Tp)
  let H (S : Finset (characterLattice T)) (k : X) (c : Q S) :=
    constantTerm F i ν S f (r S c * j k) * (W S c : ℂ)
  let a := fun y => ∫ k, w k * f (y * j k) ∂m
  let J (S : Finset (characterLattice T)) (c : Q S) := constantTerm F i ν S a (r S c) * (W S c : ℂ)
  have he (k : X) : truncation hG hi D hK hρ Tp f (x * j k) =
      ∑ S ∈ roots.powerset, sign S * ∑' c, H S k c := by
    unfold truncation
    refine Finset.sum_congr rfl fun S _ => congrArg (_ * ·) (tsum_congr fun c => ?_)
    rw [← mul_assoc ((c.out : rationalSubgroup F G) : A) x (j k)]
    simp only [H, W, r, height, hK.height_mul_right _ (hk k)]
  have hs (S : Finset (characterLattice T)) (hS : S ∈ roots.powerset) :
      Continuous (fun k => ∑' c, H S k c) ∧
      (∑' c, J S c) = ∫ k, w k * ∑' c, H S k c ∂m := by
    have hsub : (S : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
      fun _ ha => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp hS ha)
    have hU := (Standard.parabolicStructure i ν hG hi hν _ hsub).2.2.1.1
    have ht (c : Q S) := constant_average m w hj hf hiF (Standard.unipotentHom i ν S)
      hU.smooth hU.connectedSpace hU.isUnipotent (r S c)
    have hh (c : Q S) : Continuous (fun k => H S k c) := (ht c).1.mul_const _
    have hfin : {c : Q S | W S c ≠ 0}.Finite :=
      truncationFiniteness F G T i ν hG hi hν D K hK hρ S hS Tp x
    have hout (c) (hc : c ∉ hfin.toFinset) : W S c = 0 := by simpa using hc
    have hH (k : X) : (∑' c, H S k c) = ∑ c ∈ hfin.toFinset, H S k c :=
      tsum_eq_sum fun c hc => by simp only [H, hout c hc, Int.cast_zero, mul_zero]
    have hJ : (∑' c, J S c) = ∑ c ∈ hfin.toFinset, J S c :=
      tsum_eq_sum fun c hc => by simp only [J, hout c hc, Int.cast_zero, mul_zero]
    simp only [hH, hJ]
    refine ⟨continuous_finsetSum _ fun c _ => hh c, ?_⟩
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (f := fun c k => w k * H S k c) fun c _ => (w.continuous.mul (hh c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold J H ArthurTruncation.constantTerm a
    rw [(ht c).2, ← integral_mul_const]
    simp only [mul_assoc]
  simp only [he]
  refine ⟨continuous_finsetSum _ fun S hS => (hs S hS).1.const_mul _, ?_⟩
  change (∑ S ∈ roots.powerset, sign S * ∑' c, J S c) = _
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (f := fun S k => w k * (sign S * ∑' c, H S k c)) fun S hS => (w.continuous.mul ((hs S hS).1.const_mul _)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [(hs S hS).2, ← integral_const_mul]
  simp only [mul_left_comm (sign S)]

end TruncationAverage
open TruncationAverage

/-- Pointwise truncation for compact averages of smooth kernels. -/
theorem kpTruncationCompactAverage : KPTruncationCompactAverageStatement := by
  intro F _ _ G _ _ _ d hs T i _ ν hG hi hν D K hK hρ L _ _ _ m _ _ hk w u hu a
  have ha : IsAdelicTestFunction F G a := isAdelicTestFunction_leftCompactKernelAverage m hs w hu
  refine ⟨ha,fun hw => ?_,?_⟩
  · have h := isInfiniteSubgroupFiniteFunction_leftCompactKernelAverage_inv m w
      (⟨u,hu.1.1⟩ : C(AdelicGroupPoints F G, ℂ)) hw
    let A := AdelicGroupPoints F G
    let V := Submodule.span ℂ (Set.range fun k : L => fun g : A => a (g * ofInfinite F G k)⁻¹)
    have : FiniteDimensional ℂ V := h
    let M := LinearMap.funLeft ℂ ℂ (fun x : A => x⁻¹)
    refine ⟨ha.1.1,ha.2.1,?_,ha.2.2⟩
    apply Submodule.finiteDimensional_of_le (S₂ := V.map M)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    refine ⟨_,Submodule.subset_span ⟨k⁻¹,rfl⟩,?_⟩
    funext x
    change a (x⁻¹ * ofInfinite F G (k⁻¹ : L))⁻¹ = a (ofInfinite F G k * x)
    rw [mul_inv_rev, Subgroup.coe_inv, map_inv, inv_inv, inv_inv]
  · intro f hf hinv Tp x Λ b
    have hj : Continuous (fun k : L => ofInfinite F G k) :=
      (ofInfinite F G).continuous.comp continuous_subtype_val
    have _ : SecondCountableTopology (InfiniteAdelicGroupPoints F G) :=
      InfiniteAdelicGroupPoints.secondCountableTopology F G
    have _ : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology _
    have h := truncation_average m w hj (continuous_rightConvolution_of_continuous hu.1.1 hu.2.1 hf)
      (rightConvolution_isLeftInvariantUnder hinv) hG hi hν D hK hρ hk Tp x
    have he : rightConvolution F G a f = fun y =>
        ∫ k : L, w k * rightConvolution F G u f (y * ofInfinite F G k) ∂m :=
      funext (rightConvolution_leftCompactKernelAverage m w hu.1.1 hu.2.1 hf)
    rw [he]
    exact h

end Langlands.KazhdanPatterson
