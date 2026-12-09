import Langlands.Covering.KazhdanPatterson.KPPairProductWords
import Langlands.Covering.KazhdanPatterson.KPTripleCoarseShape
import Langlands.Covering.KazhdanPatterson.KPUniformProductCounts
import Langlands.Covering.KazhdanPatterson.KPPairCoarseShape
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorJacquetLengthStatement
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.Covering.KazhdanPatterson.RefinedCoveredTensorQuotient
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength
import Langlands.Covering.KazhdanPatterson.KPInducedProduct
import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonCommutation
import Langlands.Covering.KazhdanPatterson.KPMultisegmentJacquetWords
import Langlands.Covering.KazhdanPatterson.KPLeviSocleDetection
import Langlands.Covering.KazhdanPatterson.KPUniformJacquetInductionLength

/-! # Block words of the uniform Jacquet module of a product of three factors -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open Aubert.General (conjugationFunctor)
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

variable {p q r d : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hd : 0 < d)

local notation "BU" => BlockShape.uniform (p + q + r) d hd
local notation "IU" => BlockShape.leviRootSubsetEquiv ((p + q + r) * d)
  (BlockShape.uniform (p + q + r) d hd)
local notation "BT" => kpTripleCoarseShape hp hq hr hd
local notation "ST" => kpTripleCoarseRefinement hp hq hr hd
local notation "JB" => BlockShape.leviRootSubsetEquiv ((p + q + r) * d) (kpTripleCoarseShape hp hq hr hd)
local notation "kW" => kpWholeLeviEquiv ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d))

set_option maxHeartbeats 1600000 in
omit [NeZero n] in
/-- The inner tensor hypothesis of the triple refinement, from single-tensor Jacquet modules of
the three factors. -/
theorem kpTriple_exists_inner (lam : Fin (p + q + r) → KPFamilyRep (KK) H c ε D d)
    (x : KPFamilyRep (KK) H c ε D (p * d)) (y : KPFamilyRep (KK) H c ε D (q * d))
    (z : KPFamilyRep (KK) H c ε D (r * d))
    (mx : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform p d hd))
    (ωx : Subgroup.center ((𝒢) (p * d)).Extension →* ℂˣ)
    (hJx : IsGenuineMetaplecticTensorProduct (BlockShape.uniform p d hd) n ((𝒢) (p * d)) hn
      (D (p * d)) ε (fun i => (KK) ((BlockShape.uniform p d hd).size i)) H c mx hA
      (fun i => D ((BlockShape.uniform p d hd).size i)) hp
      (fun j => lam ⟨j, by have := j.isLt; change (j : ℕ) < p at this; omega⟩) ωx
      ((kpNormalizedJacquet ((𝒢) (p * d)) (D (p * d)) hn ε (BlockShape.uniform p d hd)).obj x))
    (my : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform q d hd))
    (ωy : Subgroup.center ((𝒢) (q * d)).Extension →* ℂˣ)
    (hJy : IsGenuineMetaplecticTensorProduct (BlockShape.uniform q d hd) n ((𝒢) (q * d)) hn
      (D (q * d)) ε (fun i => (KK) ((BlockShape.uniform q d hd).size i)) H c my hA
      (fun i => D ((BlockShape.uniform q d hd).size i)) hq
      (fun j => lam ⟨p + j, by have := j.isLt; change (j : ℕ) < q at this; omega⟩) ωy
      ((kpNormalizedJacquet ((𝒢) (q * d)) (D (q * d)) hn ε (BlockShape.uniform q d hd)).obj y))
    (mz : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform r d hd))
    (ωz : Subgroup.center ((𝒢) (r * d)).Extension →* ℂˣ)
    (hJz : IsGenuineMetaplecticTensorProduct (BlockShape.uniform r d hd) n ((𝒢) (r * d)) hn
      (D (r * d)) ε (fun i => (KK) ((BlockShape.uniform r d hd).size i)) H c mz hA
      (fun i => D ((BlockShape.uniform r d hd).size i)) hr
      (fun j => lam ⟨p + q + j, by have := j.isLt; change (j : ℕ) < r at this; omega⟩) ωz
      ((kpNormalizedJacquet ((𝒢) (r * d)) (D (r * d)) hn ε (BlockShape.uniform r d hd)).obj z))
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle ((ST) i)
      (fun j => (KK) (((ST) i).size j)) H c) ((𝒢) ((BT).size i)) (MonoidHom.id _)
      (((ST) i).leviEmbedding F)) :
    ∀ i, ∃ ωᵢ : Subgroup.center ((𝒢) ((BT).size i)).Extension →* ℂˣ,
      IsGenuineMetaplecticTensorProduct ((ST) i) n ((𝒢) ((BT).size i)) hn (D ((BT).size i)) ε
        (fun j => (KK) (((ST) i).size j)) H c (mᵢ i) hA (fun j => D (((ST) i).size j))
        (kpTripleCoarseRefinement_length_pos hp hq hr hd i)
        (nestedRankRep (BT) (ST) (KK) H c ε D (kpTripleFineFamily (KK) H c ε D hp hq hr hd lam) i)
        ωᵢ ((kpNormalizedJacquet ((𝒢) ((BT).size i)) (D ((BT).size i)) hn ε ((ST) i)).obj
          (blockTripleFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
            (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (Nat.mul_pos hr hd) (kpTriple_rank_sum p q r d)
            x y z i)) := by
  intro i
  obtain ⟨_ | _ | _ | j, hj⟩ := i
  · exact exists_isGenuineMetaplecticTensorProduct_of_heq_uniform (KK) hn H c ε D hA hd hp
      (s := p * d) rfl ((ST) ⟨0, hj⟩) HEq.rfl (mᵢ ⟨0, hj⟩)
      (kpTripleCoarseRefinement_length_pos hp hq hr hd _)
      (nestedRankRep (BT) (ST) (KK) H c ε D (kpTripleFineFamily (KK) H c ε D hp hq hr hd lam)
        ⟨0, hj⟩)
      (fun j => lam ⟨j, by have := j.isLt; change (j : ℕ) < p at this; omega⟩)
      (heq_nested_kpTripleFineFamily_zero (KK) H c ε D hp hq hr hd lam) x x HEq.rfl mx ωx hJx
  · exact exists_isGenuineMetaplecticTensorProduct_of_heq_uniform (KK) hn H c ε D hA hd hq
      (s := q * d) rfl ((ST) ⟨1, hj⟩) HEq.rfl (mᵢ ⟨1, hj⟩)
      (kpTripleCoarseRefinement_length_pos hp hq hr hd _)
      (nestedRankRep (BT) (ST) (KK) H c ε D (kpTripleFineFamily (KK) H c ε D hp hq hr hd lam)
        ⟨1, hj⟩)
      (fun j => lam ⟨p + j, by have := j.isLt; change (j : ℕ) < q at this; omega⟩)
      (heq_nested_kpTripleFineFamily_one (KK) H c ε D hp hq hr hd lam) y y HEq.rfl my ωy hJy
  · exact exists_isGenuineMetaplecticTensorProduct_of_heq_uniform (KK) hn H c ε D hA hd hr
      (s := r * d) rfl ((ST) ⟨2, hj⟩) HEq.rfl (mᵢ ⟨2, hj⟩)
      (kpTripleCoarseRefinement_length_pos hp hq hr hd _)
      (nestedRankRep (BT) (ST) (KK) H c ε D (kpTripleFineFamily (KK) H c ε D hp hq hr hd lam)
        ⟨2, hj⟩)
      (fun j => lam ⟨p + q + j, by have := j.isLt; change (j : ℕ) < r at this; omega⟩)
      (heq_nested_kpTripleFineFamily_two (KK) H c ε D hp hq hr hd lam) z z HEq.rfl mz ωz hJz
  · exact absurd hj (by change ¬ j + 1 + 1 + 1 < 3; omega)

set_option maxHeartbeats 4000000 in
open Classical in
include hζ hH hψ in
/-- **Block words of a product of three factors with single-tensor Jacquet modules.** Let `x`,
`y`, `z` be irreducible genuine representations of ranks `p d`, `q d`, `r d` whose normalized
Jacquet modules along the uniform shapes are metaplectic tensor products of consecutive runs of the
quasicuspidal letters `lam`, on which the lifted `n`-th power of `a` acts by `zl`. Let `P` be a
product of `(x, y, z)`. The uniform Jacquet module of `P` has finite length; its composition
factors are counted by the block permutations `e` with `e⁻¹` a triple shuffle, through irreducible
words `W e` with block scalars `zl ∘ e`; and every irreducible subrepresentation of `P` has a
composition factor with block scalars `zl`. -/
theorem kpTripleProduct_words (hlen : KPMetaplecticTensorJacquetLengthStatement.{u})
    (lam : Fin (p + q + r) → KPFamilyRep (KK) H c ε D d)
    (hlamq : ∀ i, letI := (D d).topology;
      IsKPQuasicuspidal ((𝒢) d) (D d) hn (lam i).obj.representation)
    (x : KPFamilyRep (KK) H c ε D (p * d)) (y : KPFamilyRep (KK) H c ε D (q * d))
    (z : KPFamilyRep (KK) H c ε D (r * d))
    (hx : letI := (D (p * d)).topology; x.obj.IsIrreducible)
    (hy : letI := (D (q * d)).topology; y.obj.IsIrreducible)
    (hz : letI := (D (r * d)).topology; z.obj.IsIrreducible)
    (mx : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform p d hd))
    (ωx : Subgroup.center ((𝒢) (p * d)).Extension →* ℂˣ)
    (hJx : IsGenuineMetaplecticTensorProduct (BlockShape.uniform p d hd) n ((𝒢) (p * d)) hn
      (D (p * d)) ε (fun i => (KK) ((BlockShape.uniform p d hd).size i)) H c mx hA
      (fun i => D ((BlockShape.uniform p d hd).size i)) hp
      (fun j => lam ⟨j, by have := j.isLt; change (j : ℕ) < p at this; omega⟩) ωx
      ((kpNormalizedJacquet ((𝒢) (p * d)) (D (p * d)) hn ε (BlockShape.uniform p d hd)).obj x))
    (my : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform q d hd))
    (ωy : Subgroup.center ((𝒢) (q * d)).Extension →* ℂˣ)
    (hJy : IsGenuineMetaplecticTensorProduct (BlockShape.uniform q d hd) n ((𝒢) (q * d)) hn
      (D (q * d)) ε (fun i => (KK) ((BlockShape.uniform q d hd).size i)) H c my hA
      (fun i => D ((BlockShape.uniform q d hd).size i)) hq
      (fun j => lam ⟨p + j, by have := j.isLt; change (j : ℕ) < q at this; omega⟩) ωy
      ((kpNormalizedJacquet ((𝒢) (q * d)) (D (q * d)) hn ε (BlockShape.uniform q d hd)).obj y))
    (mz : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform r d hd))
    (ωz : Subgroup.center ((𝒢) (r * d)).Extension →* ℂˣ)
    (hJz : IsGenuineMetaplecticTensorProduct (BlockShape.uniform r d hd) n ((𝒢) (r * d)) hn
      (D (r * d)) ε (fun i => (KK) ((BlockShape.uniform r d hd).size i)) H c mz hA
      (fun i => D ((BlockShape.uniform r d hd).size i)) hr
      (fun j => lam ⟨p + q + j, by have := j.isLt; change (j : ℕ) < r at this; omega⟩) ωz
      ((kpNormalizedJacquet ((𝒢) (r * d)) (D (r * d)) hn ε (BlockShape.uniform r d hd)).obj z))
    (mU : KPShapeComparison (K := KK) (H := H) (c := c) (BU)) (a : Fˣ)
    (zl : Fin (p + q + r) → ℂ)
    (hzl : ∀ i, letI := (D d).topology; ∀ v : (lam i).obj,
      (lam i).obj.representation (coverScalarPower ((𝒢) d) n a) v = zl i • v)
    (ω : Subgroup.center ((𝒢) ((p + q + r) * d)).Extension →* ℂˣ)
    (P : KPFamilyRep (KK) H c ε D ((p + q + r) * d))
    (hP : IsKPInducedProduct hn hA (KK) H c D ε (BT) (Nat.succ_pos 2)
      (blockTripleFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (Nat.mul_pos hr hd) (kpTriple_rank_sum p q r d)
        x y z) ω P) :
    letI := (D ((p + q + r) * d)).topology
    letI := (D ((p + q + r) * d)).isTopologicalGroup
    ∃ hfin : ((kpLeviJacquet ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
          (Finset.subset_univ IU)).obj
          (SmoothRep.pullback (kpWholeLeviEquiv ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)))
            P.obj)).HasFiniteLength,
      ∃ (W : Equiv.Perm (Fin (p + q + r)) →
          SmoothRep.{0, u, u} ℂ (kpStandardLevi ((𝒢) ((p + q + r) * d)) IU))
        (hW : ∀ e, (W e).IsIrreducible),
        (∀ e i, HasKPScalarAt hd mU a (W e) i (zl (e i))) ∧
        (∀ Q : SmoothRep.IrreducibleIsoClass.{0, u, u} ℂ
            (kpStandardLevi ((𝒢) ((p + q + r) * d)) IU) → Prop,
          SmoothRep.ClassCount.count Q ⟨_, hfin⟩ ≤
            ((Finset.univ.filter (fun e : Equiv.Perm (Fin (p + q + r)) =>
              IsKPUniformBlockShuffle hd
                (BlockShape.leviRootSubsetEquiv ((p + q + r) * d) (BT)) e.symm ∧
                Q (SmoothRep.irreducibleIsoClass (W e) (hW e)))).card : ℤ)) ∧
        ∀ (T : KPFamilyRep (KK) H c ε D ((p + q + r) * d)), T.obj.IsIrreducible →
          ∀ (j : T.obj ⟶ P.obj), Function.Injective (SmoothRep.hom j) →
          ∃ hfinT : ((kpLeviJacquet ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
              (Finset.subset_univ IU)).obj
              (SmoothRep.pullback (kpWholeLeviEquiv ((𝒢) ((p + q + r) * d))
                (D ((p + q + r) * d))) T.obj)).HasFiniteLength,
            1 ≤ SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU a zl)
              ⟨_, hfinT⟩ := by
  let : TopologicalSpace ((𝒢) ((p + q + r) * d)).Extension := (D ((p + q + r) * d)).topology
  let : IsTopologicalGroup ((𝒢) ((p + q + r) * d)).Extension :=
    (D ((p + q + r) * d)).isTopologicalGroup
  obtain ⟨mB0, τ, hτ0, ⟨eP⟩⟩ := hP
  have hNpos : 0 < ((p + q + r) * d) := Nat.mul_pos (by omega) hd
  let mB := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hNpos (BT)
  have hτ : IsGenuineMetaplecticTensorProduct (BT) n ((𝒢) ((p + q + r) * d)) hn
      (D ((p + q + r) * d)) ε (fun i => (KK) ((BT).size i)) H c mB hA (fun i => D ((BT).size i))
      (Nat.succ_pos 2)
      (blockTripleFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (Nat.mul_pos hr hd) (kpTriple_rank_sum p q r d)
        x y z) ω τ :=
    (isGenuineMetaplecticTensorProduct_iff_of_comparison (BT) n ((𝒢) ((p + q + r) * d)) hn
      (D ((p + q + r) * d)) ε (fun i => (KK) ((BT).size i)) H c mB mB0 hA
      (fun i => D ((BT).size i)) (Nat.succ_pos 2) _ ω τ).mpr hτ0
  have hsizepos : ∀ i, 0 < (BT).size i := fun i => (BT).positive i
  let mᵢ := fun i => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (hsizepos i) ((ST) i)
  have hCpos : 0 < ((BT).flatten (ST)).length := by
    rw [kpTripleCoarse_flatten_length]; omega
  let m₀ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hNpos ((BT).flatten (ST))
  obtain ⟨ωᵢ, hInner⟩ := Classical.axiomOfChoice
    (kpTriple_exists_inner H hn hA c hc ψ D ε hp hq hr hd lam x y z mx ωx hJx my ωy hJy mz ωz hJz
      mᵢ)
  have hπ : ∀ i, letI := (D ((BT).size i)).topology;
      (blockTripleFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (Nat.mul_pos hr hd) (kpTriple_rank_sum p q r d)
        x y z i).obj.IsIrreducible := by
    intro i
    obtain ⟨_ | _ | _ | j, hj⟩ := i
    · exact hx
    · exact hy
    · exact hz
    · exact absurd hj (by change ¬ j + 1 + 1 + 1 < 3; omega)
  have hlen' := hlen F n hζ hn hA H hH c hc ψ hψ D ε (BT) (Nat.succ_pos 2) (ST) mB
    (blockTripleFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
      (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (Nat.mul_pos hr hd) (kpTriple_rank_sum p q r d)
      x y z) ω τ hπ hτ
  have hYirr : ((refinedCoveredFineJacquetFunctor (BT) (ST) ((𝒢) ((p + q + r) * d))
      (D ((p + q + r) * d)) hn).obj τ.obj).IsIrreducible := by
    apply repLength_eq_one_iff.mp
    rw [hlen']
    exact Finset.prod_eq_one (fun i _ => repLength_eq_one_iff.mpr (hInner i).1)
  obtain ⟨X, f, hX, hf⟩ := exists_refinedCoveredInduction_tensor_embedding (BT) (ST) (KK) hn H c
    ε D mB mᵢ m₀ (Nat.succ_pos 2) (kpTripleCoarseRefinement_length_pos hp hq hr hd) hCpos
    (blockTripleFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
      (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (Nat.mul_pos hr hd) (kpTriple_rank_sum p q r d)
      x y z) τ
    (kpTripleFineFamily (KK) H c ε D hp hq hr hd lam) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) ω hπ hτ ωᵢ hInner
  have hCU := kpTripleCoarse_flatten_eq hp hq hr hd
  have hJ : kpRootShape ((p + q + r) * d) JB = BT := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : IU ⊆ JB := by
    have h := leviRootSubsetEquiv_flatten_subset (BT) (ST)
    rw [hCU] at h
    exact h
  have hC₀ : kpRootShape ((p + q + r) * d) IU = (BT).flatten (ST) :=
    (kpRootShape_leviRootSubsetEquiv ((p + q + r) * d) (BU)).trans hCU.symm
  let A := SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) JB hJ)
    τ.obj
  have hA' : A.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hτ.1
  let A0 := SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) IU
    hC₀) X.obj
  have hA0 : A0.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hX.1
  have hc0 : IsKPStandardCuspidal ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn IU A0 :=
    isKPStandardCuspidal_of_shape _ _ hn IU hC₀ X.obj
      (kpMetaplecticTensor_quasicuspidal (hτ := hX) (hFactors := fun k =>
        isKPQuasicuspidal_rankCastRep _ (hlamq _)))
  obtain ⟨f1, hf1⟩ : ∃ f1 : A ⟶ SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q + r) * d))
      (D ((p + q + r) * d)) JB hJ)
      ((refinedCoveredInductionFunctor (BT) (ST) ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d))
        hn).obj X.obj),
      Function.Injective (SmoothRep.hom f1) :=
    ⟨(SmoothRep.pullbackFunctor (kpShapeLeviEquiv ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d))
      JB hJ)).map f, hf⟩
  have R : SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) JB hJ)
      ((refinedCoveredInductionFunctor (BT) (ST) ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d))
        hn).obj X.obj) ≅
      (kpLeviInduction ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn hIJ).obj A0 :=
    refinedCoveredInductionKPLeviIso ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn (BT) (ST)
      hIJ hC₀ hJ X.obj
  obtain ⟨fA, hfA⟩ : ∃ fA : A ⟶ (kpLeviInduction ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
      hIJ).obj A0, Function.Injective (SmoothRep.hom fA) :=
    ⟨f1 ≫ R.hom, by
      intro u v huv
      exact hf1 ((SmoothRep.equivOfIso R).injective huv)⟩
  obtain ⟨-, hfinInd, hvan⟩ := kpUniform_coarseInduction_data_of_embedding hd
    ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn hIJ A hA' A0 hA0 hc0 fA hfA
  have E1 : SmoothRep.pullback (kW) P.obj ≅ SmoothRep.pullback (kW)
      ((kpNormalizedInduction ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn ε (BT)).obj τ).obj :=
    (SmoothRep.pullbackFunctor (kW)).mapIso ((ObjectProperty.ι _).mapIso eP.symm)
  have E2 : SmoothRep.pullback (kW) ((kpNormalizedInduction ((𝒢) ((p + q + r) * d))
      (D ((p + q + r) * d)) hn ε (BT)).obj τ).obj ≅
      (kpLeviInduction ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
        (Finset.subset_univ JB)).obj A :=
    kpNormalizedInductionShapeIso ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn ε JB hJ τ
  have E : SmoothRep.pullback (kW) P.obj ≅
      (kpLeviInduction ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
        (Finset.subset_univ JB)).obj A := E1 ≪≫ E2
  obtain ⟨j0, hj0⟩ : ∃ j0 : (kpLeviJacquet ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
      (Finset.subset_univ IU)).obj (SmoothRep.pullback (kW) P.obj) ⟶
      (kpLeviJacquet ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
        (Finset.subset_univ IU)).obj ((kpLeviInduction ((𝒢) ((p + q + r) * d))
          (D ((p + q + r) * d)) hn (Finset.subset_univ JB)).obj A),
      Function.Injective (SmoothRep.hom j0) :=
    ⟨(kpLeviJacquet ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
      (Finset.subset_univ IU)).map E.hom,
      (SmoothRep.equivOfIso ((kpLeviJacquet ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
        (Finset.subset_univ IU)).mapIso E)).injective⟩
  have hfin : ((kpLeviJacquet ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
      (Finset.subset_univ IU)).obj (SmoothRep.pullback (kW) P.obj)).HasFiniteLength :=
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective j0 hj0 hfinInd
  obtain ⟨W, hW, hWsc, -, hcount⟩ := kpProduct_uniformJacquet_words hd mU a (Nat.succ_pos 2) (ST)
    (kpTripleCoarseRefinement_length_pos hp hq hr hd) hCU mB mᵢ m₀
    (blockTripleFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
      (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (Nat.mul_pos hr hd) (kpTriple_rank_sum p q r d)
      x y z) ω τ hτ
    (kpTripleFineFamily (KK) H c ε D hp hq hr hd lam) ωᵢ hInner
    (fun k => zl (Fin.cast (kpTripleCoarse_flatten_length hp hq hr hd) k))
    (fun k => coverScalarPower_action_of_heq (K := KK) (H := H) (c := c) (D := D) (ε := ε) a
      (kpTripleCoarse_flatten_size hp hq hr hd k)
      (heq_kpTripleFineFamily (KK) H c ε D hp hq hr hd lam k) _ (hzl _))
    hYirr hvan P eP hfin
  refine ⟨hfin, W, hW, fun e i => ?_, hcount, ?_⟩
  · have h := hWsc e i
    have hcast : Fin.cast (kpTripleCoarse_flatten_length hp hq hr hd)
        (Fin.cast (by rw [hCU]; rfl) (e i)) = e i := Fin.ext rfl
    rw [hcast] at h
    exact h
  · intro T hT j hj
    obtain ⟨jT, hjT⟩ : ∃ jT : (kpLeviJacquet ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
        (Finset.subset_univ IU)).obj (SmoothRep.pullback (kW) T.obj) ⟶
        (kpLeviJacquet ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
          (Finset.subset_univ IU)).obj (SmoothRep.pullback (kW) P.obj),
        Function.Injective (SmoothRep.hom jT) :=
      ⟨(kpLeviJacquet ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn
        (Finset.subset_univ IU)).map ((SmoothRep.pullbackFunctor (kW)).map j),
        ExactSmoothTransport.map_injective _
          (kpLeviJacquet_isExact ((𝒢) ((p + q + r) * d)) (D ((p + q + r) * d)) hn _) _ hj⟩
    have hfinT := Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective jT hjT hfin
    refine ⟨hfinT, ?_⟩
    have h1 := kpProduct_uniformJacquet_one_le_count_of_injective hd mU a (Nat.succ_pos 2) (ST)
      (kpTripleCoarseRefinement_length_pos hp hq hr hd) hCU mB mᵢ m₀
      (blockTripleFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (Nat.mul_pos hr hd) (kpTriple_rank_sum p q r d)
        x y z) ω τ hτ
      (kpTripleFineFamily (KK) H c ε D hp hq hr hd lam) ωᵢ hInner
      (fun k => zl (Fin.cast (kpTripleCoarse_flatten_length hp hq hr hd) k))
      (fun k => coverScalarPower_action_of_heq (K := KK) (H := H) (c := c) (D := D) (ε := ε) a
        (kpTripleCoarse_flatten_size hp hq hr hd k)
        (heq_kpTripleFineFamily (KK) H c ε D hp hq hr hd lam k) _ (hzl _))
      hYirr P eP T hT j hj hfinT
    have hzl' : (fun i => zl (Fin.cast (kpTripleCoarse_flatten_length hp hq hr hd)
        (Fin.cast (by rw [hCU]; rfl) i))) = zl := funext fun i => congrArg zl (Fin.ext rfl)
    rw [hzl'] at h1
    exact h1

end KPFamily

end Langlands.KazhdanPatterson
