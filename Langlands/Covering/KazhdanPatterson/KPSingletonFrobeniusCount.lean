import Langlands.Covering.KazhdanPatterson.KPPairProductWords
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorJacquetLengthProof
import Langlands.Representation.Derivative.ShortExactFunctorLaws
import Langlands.Representation.Classification.FiniteLengthProof

/-! # Irreducible subrepresentations of a product carry the first-block part of its words -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape permutation)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

section KPFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "𝒢" => fun s : ℕ => CentralTwoCocycle.pointwiseMul
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) (determinantTwist H c)

variable {q d : ℕ} (hq : 0 < q) (hd : 0 < d)

local notation "BU" => BlockShape.uniform (1 + q) d hd
local notation "IU" => BlockShape.leviRootSubsetEquiv ((1 + q) * d)
  (BlockShape.uniform (1 + q) d hd)
local notation "BP" => kpPairCoarseShape (p := 1) Nat.one_pos hq hd
local notation "SP" => kpPairCoarseRefinement (p := 1) Nat.one_pos hq hd
local notation "JB" => BlockShape.leviRootSubsetEquiv ((1 + q) * d)
  (kpPairCoarseShape (p := 1) Nat.one_pos hq hd)
local notation "kW" => kpWholeLeviEquiv ((𝒢) ((1 + q) * d)) (D ((1 + q) * d))
local notation "JU" => kpLeviJacquet ((𝒢) ((1 + q) * d)) (D ((1 + q) * d)) hn
  (Finset.subset_univ (BlockShape.leviRootSubsetEquiv ((1 + q) * d)
    (BlockShape.uniform (1 + q) d hd)))

set_option maxHeartbeats 16000000 in
include hζ hH hψ in
/-- **Frobenius reciprocity for a product with a one-letter first factor.** Let `x` be irreducible
of rank `d` whose uniform Jacquet module is a metaplectic tensor product of one letter `lam0`, on
which the lifted `n`-th power of `a` acts by `z0`, let `W` be irreducible of rank `q d` whose
uniform Jacquet module has length `L`, and let `T` be an irreducible subrepresentation of a product
`PW` of `(x, W)`. The coarse Jacquet module of `T` maps onto the metaplectic tensor product of
`(x, W)`, whose uniform Jacquet module has length `L` and first-block scalar `z0`. Hence, for every
class predicate `Qp`, the count of `Qp` in the uniform Jacquet module of `T`, plus the count in the
uniform Jacquet module of `PW` of the classes outside `Qp` with first-block scalar `z0`, is at
least `L`. -/
theorem kpPair_sub_jacquet_count_ge (lam0 : KPFamilyRep (KK) H c ε D d)
    (x : KPFamilyRep (KK) H c ε D (1 * d)) (hx : letI := (D (1 * d)).topology; x.obj.IsIrreducible)
    (mx : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform 1 d hd))
    (ωx : Subgroup.center ((𝒢) (1 * d)).Extension →* ℂˣ)
    (hJx : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 1 d hd) n ((𝒢) (1 * d)) hn
      (D (1 * d)) ε (fun i => (KK) ((BlockShape.uniform 1 d hd).size i)) H c mx hA
      (fun i => D ((BlockShape.uniform 1 d hd).size i)) Nat.one_pos (fun _ => lam0) ωx
      ((kpNormalizedJacquet ((𝒢) (1 * d)) (D (1 * d)) hn ε (BlockShape.uniform 1 d hd)).obj x))
    (W : KPFamilyRep (KK) H c ε D (q * d)) (hW : letI := (D (q * d)).topology; W.obj.IsIrreducible)
    (L : ℕ) (hWlen : letI := (D (q * d)).topology; repLength ((kpNormalizedJacquet ((𝒢) (q * d))
      (D (q * d)) hn ε (BlockShape.uniform q d hd)).obj W).obj.representation = L)
    (mU : KPShapeComparison (K := KK) (H := H) (c := c) (BU)) (a : Fˣ) (z0 : ℂ)
    (hz0 : letI := (D d).topology; ∀ v : lam0.obj,
      lam0.obj.representation (coverScalarPower ((𝒢) d) n a) v = z0 • v)
    (ω : Subgroup.center ((𝒢) ((1 + q) * d)).Extension →* ℂˣ)
    (PW : KPFamilyRep (KK) H c ε D ((1 + q) * d))
    (hPW : IsKPInducedProduct hn hA (KK) H c D ε (BP) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos hq hd) (kpPair_rank_sum 1 q d) x W) ω PW)
    (hfinP : letI := (D ((1 + q) * d)).topology; letI := (D ((1 + q) * d)).isTopologicalGroup;
      ((JU).obj (SmoothRep.pullback (kW) PW.obj)).HasFiniteLength)
    (T : KPFamilyRep (KK) H c ε D ((1 + q) * d))
    (hT : letI := (D ((1 + q) * d)).topology; T.obj.IsIrreducible)
    (j : T.obj ⟶ PW.obj)
    (hj : letI := (D ((1 + q) * d)).topology; Function.Injective (SmoothRep.hom j)) :
    letI := (D ((1 + q) * d)).topology
    letI := (D ((1 + q) * d)).isTopologicalGroup
    ∃ hfinT : ((JU).obj (SmoothRep.pullback (kW) T.obj)).HasFiniteLength,
      ∀ Qp : SmoothRep.IrreducibleIsoClass.{0, u, u} ℂ
          (kpStandardLevi ((𝒢) ((1 + q) * d)) IU) → Prop,
        (L : ℤ) ≤ SmoothRep.ClassCount.count Qp ⟨_, hfinT⟩ +
          SmoothRep.ClassCount.count (fun z => ¬ Qp z ∧ SmoothRep.ClassCount.classPred
            (fun X => HasKPScalarAt hd mU a X ⟨0, by omega⟩ z0)
            (fun e h => h.of_iso hd mU a e) z) ⟨_, hfinP⟩ := by
  let : TopologicalSpace ((𝒢) ((1 + q) * d)).Extension := (D ((1 + q) * d)).topology
  let : IsTopologicalGroup ((𝒢) ((1 + q) * d)).Extension := (D ((1 + q) * d)).isTopologicalGroup
  obtain ⟨mB0, τ, hτ0, ⟨eP⟩⟩ := hPW
  have hNpos : 0 < (1 + q) * d := Nat.mul_pos (by omega) hd
  let mB := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hNpos (BP)
  have hτ : IsGenuineMetaplecticTensorProduct (BP) n ((𝒢) ((1 + q) * d)) hn (D ((1 + q) * d)) ε
      (fun i => (KK) ((BP).size i)) H c mB hA (fun i => D ((BP).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos hq hd) (kpPair_rank_sum 1 q d) x W) ω τ :=
    (isGenuineMetaplecticTensorProduct_iff_of_comparison (BP) n ((𝒢) ((1 + q) * d)) hn
      (D ((1 + q) * d)) ε (fun i => (KK) ((BP).size i)) H c mB mB0 hA (fun i => D ((BP).size i))
      Nat.zero_lt_two _ ω τ).mpr hτ0
  have hπ : ∀ i, letI := (D ((BP).size i)).topology;
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos hq hd) (kpPair_rank_sum 1 q d) x W
          i).obj.IsIrreducible := by
    intro i
    obtain ⟨_ | _ | k, hk⟩ := i
    · exact hx
    · exact hW
    · exact absurd hk (by change ¬ k + 1 + 1 < 2; omega)
  have hsizepos : ∀ i, 0 < (BP).size i := fun i => (BP).positive i
  let mᵢ := fun i => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (hsizepos i) ((SP) i)
  let m₀ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hNpos ((BP).flatten (SP))
  have hCU := kpPairCoarse_flatten_eq Nat.one_pos hq hd
  have hJ : kpRootShape ((1 + q) * d) JB = BP := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : IU ⊆ JB := by
    have h := leviRootSubsetEquiv_flatten_subset (BP) (SP)
    rw [hCU] at h
    exact h
  have hC₀ : kpRootShape ((1 + q) * d) IU = (BP).flatten (SP) :=
    (kpRootShape_leviRootSubsetEquiv ((1 + q) * d) (BU)).trans hCU.symm
  let A := SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((1 + q) * d)) (D ((1 + q) * d)) JB hJ)
    τ.obj
  have hA' : A.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hτ.1
  -- the induction model of `PW` and the Frobenius quotient
  have E1 : SmoothRep.pullback (kW) PW.obj ≅ SmoothRep.pullback (kW)
      ((kpNormalizedInduction ((𝒢) ((1 + q) * d)) (D ((1 + q) * d)) hn ε (BP)).obj τ).obj :=
    (SmoothRep.pullbackFunctor (kW)).mapIso ((ObjectProperty.ι _).mapIso eP.symm)
  have E2 := kpNormalizedInductionShapeIso ((𝒢) ((1 + q) * d)) (D ((1 + q) * d)) hn ε JB hJ τ
  have hT' : (SmoothRep.pullback (kW) T.obj).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hT
  obtain ⟨qA, hqA⟩ := kpLeviJacquet_hasInducingQuotient ((𝒢) ((1 + q) * d)) (D ((1 + q) * d)) hn
    (Finset.subset_univ JB) A hA' (SmoothRep.pullback (kW) T.obj) hT'
    ((SmoothRep.pullbackFunctor (kW)).map j ≫ (E1 ≪≫ E2).hom)
    (fun u v huv => hj ((SmoothRep.equivOfIso (E1 ≪≫ E2)).injective huv))
  -- transitivity of Jacquet modules
  obtain ⟨eSt⟩ := (kpLeviParabolicStages F ((1 + q) * d) n ((𝒢) ((1 + q) * d))
    (D ((1 + q) * d)) hn).1 IU JB Finset.univ hIJ (Finset.subset_univ JB)
  let R := (kpLeviJacquet ((𝒢) ((1 + q) * d)) (D ((1 + q) * d)) hn hIJ).obj A
  let qR : (JU).obj (SmoothRep.pullback (kW) T.obj) ⟶ R :=
    (eSt.app (SmoothRep.pullback (kW) T.obj)).inv ≫
      (kpLeviJacquet ((𝒢) ((1 + q) * d)) (D ((1 + q) * d)) hn hIJ).map qA
  have hqR : Function.Surjective (SmoothRep.hom qR) :=
    (Derivative.LevelCalculus.map_surjective_of_exact
      (kpLeviJacquet_isExact ((𝒢) ((1 + q) * d)) (D ((1 + q) * d)) hn hIJ) qA hqA).comp
      (SmoothRep.equivOfIso (eSt.app (SmoothRep.pullback (kW) T.obj)).symm).surjective
  have hJT : Function.Injective (SmoothRep.hom ((JU).map ((SmoothRep.pullbackFunctor (kW)).map j))) :=
    ExactSmoothTransport.map_injective _
      (kpLeviJacquet_isExact ((𝒢) ((1 + q) * d)) (D ((1 + q) * d)) hn _) _ hj
  have hfinT : ((JU).obj (SmoothRep.pullback (kW) T.obj)).HasFiniteLength :=
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective _ hJT hfinP
  have hfinR : R.HasFiniteLength :=
    IsFiniteLength.of_surjective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
      (SmoothRep.hom qR)) hfinT hqR
  -- the length of `R`
  have hlenR : repLength R.representation = L := by
    have hprod := kpMetaplecticTensorJacquetLength F n hζ hn hA H hH c hc ψ hψ D ε (BP)
      Nat.zero_lt_two (SP) mB _ ω τ hπ hτ
    have h2 : ∀ f : Fin (BP).length → ℕ∞, ∏ i, f i = f ⟨0, Nat.zero_lt_two⟩ * f ⟨1, Nat.one_lt_two⟩ :=
      fun f => Fin.prod_univ_two f
    rw [h2] at hprod
    have h0 := repLength_eq_one_iff.mpr hJx.1
    rw [repLength_congr (SmoothRep.equivOfIso (refinedCoveredFineJacquetKPLeviIso ((𝒢) ((1 + q) * d))
      (D ((1 + q) * d)) hn (BP) (SP) hIJ hC₀ hJ τ.obj).symm)]
    refine (FiniteLengthAssembly.length_comp_surjective _ _
      (kpShapeLeviEquiv ((𝒢) ((1 + q) * d)) (D ((1 + q) * d)) IU hC₀).surjective).symm.trans ?_
    exact hprod.trans ((congrArg₂ (· * ·) h0 hWlen).trans (one_mul _))
  -- the first-block scalar of `R`
  have hR0 : HasKPScalarAt hd mU a R ⟨0, by omega⟩ z0 := by
    obtain ⟨ω₀, hInner0⟩ := exists_isGenuineMetaplecticTensorProduct_of_heq_uniform (KK) hn H c ε D
      hA hd Nat.one_pos (s := 1 * d) rfl ((SP) ⟨0, Nat.zero_lt_two⟩) HEq.rfl
      (mᵢ ⟨0, Nat.zero_lt_two⟩) (kpPairCoarseRefinement_length_pos Nat.one_pos hq hd _)
      (nestedRankRep (BP) (SP) (KK) H c ε D
        (kpPairFineFamily (KK) H c ε D Nat.one_pos hq hd (fun _ => lam0)) ⟨0, Nat.zero_lt_two⟩)
      (fun j => (fun _ : Fin (1 + q) => lam0) ⟨j, by have := j.isLt; change (j : ℕ) < 1 at this; omega⟩)
      (heq_nested_kpPairFineFamily_zero (KK) H c ε D Nat.one_pos hq hd (fun _ => lam0)) x x
      HEq.rfl mx ωx hJx
    have hzα : ∀ k, letI := (D (((BP).flatten (SP)).size k)).topology;
        ∀ v : (kpPairFineFamily (KK) H c ε D Nat.one_pos hq hd (fun _ => lam0) k).obj,
          (kpPairFineFamily (KK) H c ε D Nat.one_pos hq hd (fun _ => lam0) k).obj.representation
            (coverScalarPower ((𝒢) (((BP).flatten (SP)).size k)) n a) v = z0 • v := fun k =>
      coverScalarPower_action_of_heq (K := KK) (H := H) (c := c) (D := D) (ε := ε) a
        (kpPairCoarse_flatten_size Nat.one_pos hq hd k)
        (heq_kpPairFineFamily (KK) H c ε D Nat.one_pos hq hd (fun _ => lam0) k) _ hz0
    have hscal := refinedCoveredFineJacquet_innerScalar_apply (BP) (SP) (KK) hn H c ε D hA mB mᵢ m₀
      Nat.zero_lt_two (kpPairCoarseRefinement_length_pos Nat.one_pos hq hd)
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos hq hd) (kpPair_rank_sum 1 q d) x W) τ
      (kpPairFineFamily (KK) H c ε D Nat.one_pos hq hd (fun _ => lam0)) ω hτ
      ⟨0, Nat.zero_lt_two⟩ ω₀ hInner0 ⟨0, Nat.one_pos⟩ a z0
      (coverScalarPower_action_of_heq (K := KK) (H := H) (c := c) (D := D) (ε := ε) a
        ((BP).flatten_size_flattenBlockEquiv (SP) ⟨⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.one_pos⟩⟩).symm
        (heq_nestedRankRep (KK) H c ε D (BP) (SP) _ ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.one_pos⟩) _
        (hzα _))
    have h1 := hasKPScalarAt_pullback_flatten (hA := hA) hd mU a (SP) hCU m₀ _
      ((BP).flattenBlockEquiv (SP) ⟨⟨0, Nat.zero_lt_two⟩, ⟨0, Nat.one_pos⟩⟩) ⟨0, by omega⟩
      (kpPairCoarse_flattenIndex_zero Nat.one_pos hq hd ⟨0, Nat.one_pos⟩) z0 hscal
    exact h1.of_iso hd mU a (refinedCoveredFineJacquetKPLeviIso ((𝒢) ((1 + q) * d))
      (D ((1 + q) * d)) hn (BP) (SP) hIJ hC₀ hJ τ.obj)
  -- counting
  refine ⟨hfinT, fun Qp => ?_⟩
  let Q0 := SmoothRep.ClassCount.classPred (fun X => HasKPScalarAt hd mU a X ⟨0, by omega⟩ z0)
    (fun e h => h.of_iso hd mU a e)
  have hRT : ∀ Q', SmoothRep.ClassCount.count Q' ⟨R, hfinR⟩ ≤
      SmoothRep.ClassCount.count Q' ⟨_, hfinT⟩ := fun Q' =>
    SmoothRep.ClassCount.count_le_of_surjective Q' ⟨_, hfinT⟩ ⟨R, hfinR⟩ _ hqR
  have hTP : ∀ Q', SmoothRep.ClassCount.count Q' ⟨_, hfinT⟩ ≤
      SmoothRep.ClassCount.count Q' ⟨_, hfinP⟩ := fun Q' =>
    SmoothRep.ClassCount.count_le_of_injective Q' ⟨_, hfinT⟩ ⟨_, hfinP⟩ _ hJT
  have htot := SmoothRep.ClassCount.count_true_eq_of_repLength L ⟨R, hfinR⟩ hlenR
  have hnot0 : SmoothRep.ClassCount.count (fun z => ¬ Q0 z) ⟨R, hfinR⟩ = 0 :=
    SmoothRep.ClassCount.count_eq_zero_of_forall _ _ (fun X hX hsub hn0 =>
      hn0 (HasKPScalarAt.of_isSubquotient hd mU a hsub hR0))
  have s1 := SmoothRep.ClassCount.count_split (fun _ => True) Qp ⟨R, hfinR⟩
  have s2 := SmoothRep.ClassCount.count_split (fun z => True ∧ ¬ Qp z) Q0 ⟨R, hfinR⟩
  have a1 := SmoothRep.ClassCount.count_mono (Q := fun z => True ∧ Qp z) (R := Qp)
    (fun _ h => h.2) ⟨R, hfinR⟩
  have a2 := SmoothRep.ClassCount.count_mono (Q := fun z => (True ∧ ¬ Qp z) ∧ Q0 z)
    (R := fun z => ¬ Qp z ∧ Q0 z) (fun _ h => ⟨h.1.2, h.2⟩) ⟨R, hfinR⟩
  have a3 := SmoothRep.ClassCount.count_mono (Q := fun z => (True ∧ ¬ Qp z) ∧ ¬ Q0 z)
    (R := fun z => ¬ Q0 z) (fun _ h => h.2) ⟨R, hfinR⟩
  have b1 := hRT Qp
  have b2 := (hRT (fun z => ¬ Qp z ∧ Q0 z)).trans (hTP (fun z => ¬ Qp z ∧ Q0 z))
  show (L : ℤ) ≤ SmoothRep.ClassCount.count Qp ⟨_, hfinT⟩ +
    SmoothRep.ClassCount.count (fun z => ¬ Qp z ∧ Q0 z) ⟨_, hfinP⟩
  omega

end KPFamily

end Langlands.KazhdanPatterson
