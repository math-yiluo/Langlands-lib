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

/-! # Block words of the uniform Jacquet module of a product of two factors -/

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

variable {p q d : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)

local notation "BU" => BlockShape.uniform (p + q) d hd
local notation "IU" => BlockShape.leviRootSubsetEquiv ((p + q) * d) (BlockShape.uniform (p + q) d hd)
local notation "BP" => kpPairCoarseShape hp hq hd
local notation "SP" => kpPairCoarseRefinement hp hq hd
local notation "JB" => BlockShape.leviRootSubsetEquiv ((p + q) * d) (kpPairCoarseShape hp hq hd)
local notation "kW" => kpWholeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d))

omit [NeZero n] in
/-- The ranks of the two blocks of the pair shape add up to `(p + q) d`. -/
theorem kpPair_rank_sum (p q d : ℕ) : p * d + q * d = (p + q) * d := by ring

set_option maxHeartbeats 1600000 in
omit [NeZero n] in
/-- The inner tensor hypothesis of the pair refinement, from single-tensor Jacquet modules of
the two factors. -/
theorem kpPair_exists_inner (lam : Fin (p + q) → KPFamilyRep (KK) H c ε D d)
    (x : KPFamilyRep (KK) H c ε D (p * d)) (y : KPFamilyRep (KK) H c ε D (q * d))
    (mx : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform p d hd)
      (fun i => (KK) ((BlockShape.uniform p d hd).size i)) H c) ((𝒢) (p * d))
      (MonoidHom.id _) ((BlockShape.uniform p d hd).leviEmbedding F))
    (ωx : Subgroup.center ((𝒢) (p * d)).Extension →* ℂˣ)
    (hJx : IsGenuineMetaplecticTensorProduct (BlockShape.uniform p d hd) n ((𝒢) (p * d)) hn
      (D (p * d)) ε (fun i => (KK) ((BlockShape.uniform p d hd).size i)) H c mx hA
      (fun i => D ((BlockShape.uniform p d hd).size i)) hp
      (fun j => lam ⟨j, by have := j.isLt; change (j : ℕ) < p at this; omega⟩) ωx
      ((kpNormalizedJacquet ((𝒢) (p * d)) (D (p * d)) hn ε (BlockShape.uniform p d hd)).obj x))
    (my : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform q d hd)
      (fun i => (KK) ((BlockShape.uniform q d hd).size i)) H c) ((𝒢) (q * d))
      (MonoidHom.id _) ((BlockShape.uniform q d hd).leviEmbedding F))
    (ωy : Subgroup.center ((𝒢) (q * d)).Extension →* ℂˣ)
    (hJy : IsGenuineMetaplecticTensorProduct (BlockShape.uniform q d hd) n ((𝒢) (q * d)) hn
      (D (q * d)) ε (fun i => (KK) ((BlockShape.uniform q d hd).size i)) H c my hA
      (fun i => D ((BlockShape.uniform q d hd).size i)) hq
      (fun j => lam ⟨p + j, by have := j.isLt; change (j : ℕ) < q at this; omega⟩) ωy
      ((kpNormalizedJacquet ((𝒢) (q * d)) (D (q * d)) hn ε (BlockShape.uniform q d hd)).obj y))
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle ((SP) i)
      (fun j => (KK) (((SP) i).size j)) H c) ((𝒢) ((BP).size i)) (MonoidHom.id _)
      (((SP) i).leviEmbedding F)) :
    ∀ i, ∃ ωᵢ : Subgroup.center ((𝒢) ((BP).size i)).Extension →* ℂˣ,
      IsGenuineMetaplecticTensorProduct ((SP) i) n ((𝒢) ((BP).size i)) hn (D ((BP).size i)) ε
        (fun j => (KK) (((SP) i).size j)) H c (mᵢ i) hA (fun j => D (((SP) i).size j))
        (kpPairCoarseRefinement_length_pos hp hq hd i)
        (nestedRankRep (BP) (SP) (KK) H c ε D (kpPairFineFamily (KK) H c ε D hp hq hd lam) i) ωᵢ
        ((kpNormalizedJacquet ((𝒢) ((BP).size i)) (D ((BP).size i)) hn ε ((SP) i)).obj
          (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
            (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (kpPair_rank_sum p q d) x y i)) := by
  intro i
  obtain ⟨_ | _ | j, hj⟩ := i
  · exact exists_isGenuineMetaplecticTensorProduct_of_heq_uniform (KK) hn H c ε D hA hd hp
      (s := p * d) rfl ((SP) ⟨0, hj⟩) HEq.rfl (mᵢ ⟨0, hj⟩) (kpPairCoarseRefinement_length_pos hp hq hd _)
      (nestedRankRep (BP) (SP) (KK) H c ε D (kpPairFineFamily (KK) H c ε D hp hq hd lam) ⟨0, hj⟩)
      (fun j => lam ⟨j, by have := j.isLt; change (j : ℕ) < p at this; omega⟩)
      (heq_nested_kpPairFineFamily_zero (KK) H c ε D hp hq hd lam) x x HEq.rfl mx ωx hJx
  · exact exists_isGenuineMetaplecticTensorProduct_of_heq_uniform (KK) hn H c ε D hA hd hq
      (s := q * d) rfl ((SP) ⟨1, hj⟩) HEq.rfl (mᵢ ⟨1, hj⟩) (kpPairCoarseRefinement_length_pos hp hq hd _)
      (nestedRankRep (BP) (SP) (KK) H c ε D (kpPairFineFamily (KK) H c ε D hp hq hd lam) ⟨1, hj⟩)
      (fun j => lam ⟨p + j, by have := j.isLt; change (j : ℕ) < q at this; omega⟩)
      (heq_nested_kpPairFineFamily_one (KK) H c ε D hp hq hd lam) y y HEq.rfl my ωy hJy
  · exact absurd hj (by change ¬ j + 1 + 1 < 2; omega)

set_option maxHeartbeats 4000000 in
open Classical in
include hζ hH hψ in
/-- **Block words of a product of two factors with single-tensor Jacquet modules.** Let `x` and
`y` be irreducible genuine representations of ranks `p d` and `q d` whose normalized Jacquet
modules along the uniform shapes are metaplectic tensor products of the quasicuspidal letters
`lam 0, …, lam (p-1)` and `lam p, …, lam (p+q-1)`, on which the lifted `n`-th power of `a` acts by
`zl`. Let `P` be a product of `(x, y)` at the central character `ω`. Then `P` embeds in the
induction of an irreducible cuspidal representation `A0` of the uniform covered Levi, and `A0` is
isomorphic to the reading of a metaplectic tensor product of `lam` for `ω`; the uniform Jacquet
module of `P` has length `binom(p + q, p)` and finite length; its composition factors are counted by
the block permutations `e` with `e⁻¹` a pair shuffle, through irreducible words `W e` with block
scalars `zl ∘ e`, each the reading of a metaplectic tensor product of `lam ∘ e`; and every
irreducible subrepresentation of `P` has a composition factor with block scalars `zl`. -/
theorem kpPairProduct_words (hlen : KPMetaplecticTensorJacquetLengthStatement.{u})
    (lam : Fin (p + q) → KPFamilyRep (KK) H c ε D d)
    (hlamq : ∀ i, letI := (D d).topology;
      IsKPQuasicuspidal ((𝒢) d) (D d) hn (lam i).obj.representation)
    (x : KPFamilyRep (KK) H c ε D (p * d)) (y : KPFamilyRep (KK) H c ε D (q * d))
    (hx : letI := (D (p * d)).topology; x.obj.IsIrreducible)
    (hy : letI := (D (q * d)).topology; y.obj.IsIrreducible)
    (mx : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform p d hd)
      (fun i => (KK) ((BlockShape.uniform p d hd).size i)) H c) ((𝒢) (p * d))
      (MonoidHom.id _) ((BlockShape.uniform p d hd).leviEmbedding F))
    (ωx : Subgroup.center ((𝒢) (p * d)).Extension →* ℂˣ)
    (hJx : IsGenuineMetaplecticTensorProduct (BlockShape.uniform p d hd) n ((𝒢) (p * d)) hn
      (D (p * d)) ε (fun i => (KK) ((BlockShape.uniform p d hd).size i)) H c mx hA
      (fun i => D ((BlockShape.uniform p d hd).size i)) hp
      (fun j => lam ⟨j, by have := j.isLt; change (j : ℕ) < p at this; omega⟩) ωx
      ((kpNormalizedJacquet ((𝒢) (p * d)) (D (p * d)) hn ε (BlockShape.uniform p d hd)).obj x))
    (my : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform q d hd)
      (fun i => (KK) ((BlockShape.uniform q d hd).size i)) H c) ((𝒢) (q * d))
      (MonoidHom.id _) ((BlockShape.uniform q d hd).leviEmbedding F))
    (ωy : Subgroup.center ((𝒢) (q * d)).Extension →* ℂˣ)
    (hJy : IsGenuineMetaplecticTensorProduct (BlockShape.uniform q d hd) n ((𝒢) (q * d)) hn
      (D (q * d)) ε (fun i => (KK) ((BlockShape.uniform q d hd).size i)) H c my hA
      (fun i => D ((BlockShape.uniform q d hd).size i)) hq
      (fun j => lam ⟨p + j, by have := j.isLt; change (j : ℕ) < q at this; omega⟩) ωy
      ((kpNormalizedJacquet ((𝒢) (q * d)) (D (q * d)) hn ε (BlockShape.uniform q d hd)).obj y))
    (mU : KPShapeComparison (K := KK) (H := H) (c := c) (BU)) (a : Fˣ) (zl : Fin (p + q) → ℂ)
    (hzl : ∀ i, letI := (D d).topology; ∀ v : (lam i).obj,
      (lam i).obj.representation (coverScalarPower ((𝒢) d) n a) v = zl i • v)
    (ω : Subgroup.center ((𝒢) ((p + q) * d)).Extension →* ℂˣ)
    (P : KPFamilyRep (KK) H c ε D ((p + q) * d))
    (hP : IsKPInducedProduct hn hA (KK) H c D ε (BP) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (kpPair_rank_sum p q d) x y) ω P) :
    letI := (D ((p + q) * d)).topology
    letI := (D ((p + q) * d)).isTopologicalGroup
    ∃ (A0 : SmoothRep.{0, u, u} ℂ (kpStandardLevi ((𝒢) ((p + q) * d)) IU)),
      A0.IsIrreducible ∧ IsKPStandardCuspidal ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn IU A0 ∧
      (∃ X' : KPGenuineLeviSmoothRep.{u, u} ((𝒢) ((p + q) * d)) (D ((p + q) * d)).topology ε (BU),
        IsGenuineMetaplecticTensorProduct (BU) n ((𝒢) ((p + q) * d)) hn (D ((p + q) * d)) ε
          (fun i => (KK) ((BU).size i)) H c mU hA (fun i => D ((BU).size i))
          (show 0 < p + q by omega) (fun i => lam i) ω X' ∧
        Nonempty (A0 ≅ SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d))
          (IU) (kpRootShape_leviRootSubsetEquiv _ _)) X'.obj)) ∧
      SmoothRep.IsSubrepresentation
        (SmoothRep.pullback (kpWholeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d))) P.obj)
        ((kpLeviInduction ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ IU)).obj A0) ∧
      repLength ((kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ IU)).obj
          (SmoothRep.pullback (kpWholeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)))
            P.obj)).representation = (((p + q).choose p : ℕ) : ℕ∞) ∧
      ∃ hfin : ((kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ IU)).obj
          (SmoothRep.pullback (kpWholeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)))
            P.obj)).HasFiniteLength,
      ∃ (W : Equiv.Perm (Fin (p + q)) →
          SmoothRep.{0, u, u} ℂ (kpStandardLevi ((𝒢) ((p + q) * d)) IU))
        (hW : ∀ e, (W e).IsIrreducible),
        (∀ e i, HasKPScalarAt hd mU a (W e) i (zl (e i))) ∧
        (∀ e : Equiv.Perm (Fin (p + q)), ∃ Xe : KPGenuineLeviSmoothRep.{u, u} ((𝒢) ((p + q) * d))
            (D ((p + q) * d)).topology ε (BU),
          IsGenuineMetaplecticTensorProduct (BU) n ((𝒢) ((p + q) * d)) hn (D ((p + q) * d)) ε
            (fun i => (KK) ((BU).size i)) H c mU hA (fun i => D ((BU).size i))
            (show 0 < p + q by omega) (fun i => lam (e i)) ω Xe ∧
          Nonempty (W e ≅ SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d))
            (IU) (kpRootShape_leviRootSubsetEquiv _ _)) Xe.obj)) ∧
        (∀ Q : SmoothRep.IrreducibleIsoClass.{0, u, u} ℂ
            (kpStandardLevi ((𝒢) ((p + q) * d)) IU) → Prop,
          SmoothRep.ClassCount.count Q ⟨_, hfin⟩ ≤
            ((Finset.univ.filter (fun e : Equiv.Perm (Fin (p + q)) =>
              IsKPUniformBlockShuffle hd
                (BlockShape.leviRootSubsetEquiv ((p + q) * d) (BP)) e.symm ∧
                Q (SmoothRep.irreducibleIsoClass (W e) (hW e)))).card : ℤ)) ∧
        ∀ (T : KPFamilyRep (KK) H c ε D ((p + q) * d)), T.obj.IsIrreducible →
          ∀ (j : T.obj ⟶ P.obj), Function.Injective (SmoothRep.hom j) →
          ∃ hfinT : ((kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn
              (Finset.subset_univ IU)).obj
              (SmoothRep.pullback (kpWholeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)))
                T.obj)).HasFiniteLength,
            1 ≤ SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU a zl)
              ⟨_, hfinT⟩ := by
  let : TopologicalSpace ((𝒢) ((p + q) * d)).Extension := (D ((p + q) * d)).topology
  let : IsTopologicalGroup ((𝒢) ((p + q) * d)).Extension := (D ((p + q) * d)).isTopologicalGroup
  obtain ⟨mB0, τ, hτ0, ⟨eP⟩⟩ := hP
  have hNpos : 0 < ((p + q) * d) := Nat.mul_pos (by omega) hd
  let mB := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hNpos (BP)
  have hτ : IsGenuineMetaplecticTensorProduct (BP) n ((𝒢) ((p + q) * d)) hn (D ((p + q) * d)) ε
      (fun i => (KK) ((BP).size i)) H c mB hA (fun i => D ((BP).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (kpPair_rank_sum p q d) x y) ω τ :=
    (isGenuineMetaplecticTensorProduct_iff_of_comparison (BP) n ((𝒢) ((p + q) * d)) hn (D ((p + q) * d)) ε
      (fun i => (KK) ((BP).size i)) H c mB mB0 hA (fun i => D ((BP).size i)) Nat.zero_lt_two
      _ ω τ).mpr hτ0
  have hsizepos : ∀ i, 0 < (BP).size i := fun i => (BP).positive i
  let mᵢ := fun i => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (hsizepos i) ((SP) i)
  have hCpos : 0 < ((BP).flatten (SP)).length := by
    rw [kpPairCoarse_flatten_length]; omega
  let m₀ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hNpos ((BP).flatten (SP))
  obtain ⟨ωᵢ, hInner⟩ := Classical.axiomOfChoice
    (kpPair_exists_inner H hn hA c hc ψ D ε hp hq hd lam x y mx ωx hJx my ωy hJy mᵢ)
  have hπ : ∀ i, letI := (D ((BP).size i)).topology;
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (kpPair_rank_sum p q d) x y i).obj.IsIrreducible := by
    intro i
    obtain ⟨_ | _ | j, hj⟩ := i
    · exact hx
    · exact hy
    · exact absurd hj (by change ¬ j + 1 + 1 < 2; omega)
  -- the refined Jacquet module of `τ` is irreducible
  have hlen' := hlen F n hζ hn hA H hH c hc ψ hψ D ε (BP) Nat.zero_lt_two (SP) mB
    (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
      (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (kpPair_rank_sum p q d) x y) ω τ hπ hτ
  have hYirr : ((refinedCoveredFineJacquetFunctor (BP) (SP) ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn).obj
      τ.obj).IsIrreducible := by
    apply repLength_eq_one_iff.mp
    rw [hlen']
    exact Finset.prod_eq_one (fun i _ => repLength_eq_one_iff.mpr (hInner i).1)
  -- the embedding into a cuspidal induction
  obtain ⟨X, f, hX, hf⟩ := exists_refinedCoveredInduction_tensor_embedding (BP) (SP) (KK) hn H c
    ε D mB mᵢ m₀ Nat.zero_lt_two (kpPairCoarseRefinement_length_pos hp hq hd) hCpos
    (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
      (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (kpPair_rank_sum p q d) x y) τ
    (kpPairFineFamily (KK) H c ε D hp hq hd lam) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    ω hπ hτ ωᵢ hInner
  have hCU := kpPairCoarse_flatten_eq hp hq hd
  have hJ : kpRootShape ((p + q) * d) JB = BP := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : IU ⊆ JB := by
    have h := leviRootSubsetEquiv_flatten_subset (BP) (SP)
    rw [hCU] at h
    exact h
  have hC₀ : kpRootShape ((p + q) * d) IU = (BP).flatten (SP) :=
    (kpRootShape_leviRootSubsetEquiv ((p + q) * d) (BU)).trans hCU.symm
  let A := SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)) JB hJ) τ.obj
  have hA' : A.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hτ.1
  let A0 := SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)) IU hC₀) X.obj
  have hA0 : A0.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hX.1
  have hc0 : IsKPStandardCuspidal ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn IU A0 :=
    isKPStandardCuspidal_of_shape _ _ hn IU hC₀ X.obj
      (kpMetaplecticTensor_quasicuspidal (hτ := hX) (hFactors := fun k =>
        isKPQuasicuspidal_rankCastRep _ (hlamq _)))
  obtain ⟨f1, hf1⟩ : ∃ f1 : A ⟶ SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)) JB hJ)
      ((refinedCoveredInductionFunctor (BP) (SP) ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn).obj X.obj),
      Function.Injective (SmoothRep.hom f1) :=
    ⟨(SmoothRep.pullbackFunctor (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)) JB hJ)).map f, hf⟩
  have R : SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)) JB hJ)
      ((refinedCoveredInductionFunctor (BP) (SP) ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn).obj X.obj) ≅
      (kpLeviInduction ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn hIJ).obj A0 :=
    refinedCoveredInductionKPLeviIso ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (BP) (SP) hIJ hC₀ hJ X.obj
  obtain ⟨fA, hfA⟩ : ∃ fA : A ⟶ (kpLeviInduction ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn hIJ).obj A0,
      Function.Injective (SmoothRep.hom fA) :=
    ⟨f1 ≫ R.hom, by
      intro u v huv
      exact hf1 ((SmoothRep.equivOfIso R).injective huv)⟩
  obtain ⟨⟨g, hg⟩, hfinInd, hvan⟩ := kpUniform_coarseInduction_data_of_embedding hd ((𝒢) ((p + q) * d))
    (D ((p + q) * d)) hn hIJ A hA' A0 hA0 hc0 fA hfA
  have E1 : SmoothRep.pullback (kW) P.obj ≅ SmoothRep.pullback (kW)
      ((kpNormalizedInduction ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (BP)).obj τ).obj :=
    (SmoothRep.pullbackFunctor (kW)).mapIso ((ObjectProperty.ι _).mapIso eP.symm)
  have E2 : SmoothRep.pullback (kW) ((kpNormalizedInduction ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (BP)).obj τ).obj ≅
      (kpLeviInduction ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ JB)).obj A :=
    kpNormalizedInductionShapeIso ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε JB hJ τ
  have E : SmoothRep.pullback (kW) P.obj ≅
      (kpLeviInduction ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ JB)).obj A := E1 ≪≫ E2
  have hsubP : SmoothRep.IsSubrepresentation (SmoothRep.pullback (kW) P.obj)
      ((kpLeviInduction ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ IU)).obj A0) :=
    ⟨E.hom ≫ g, by
      intro u v huv
      exact (SmoothRep.equivOfIso E).injective (hg huv)⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : (kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ IU)).obj
      (SmoothRep.pullback (kW) P.obj) ⟶ (kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ IU)).obj
      ((kpLeviInduction ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ JB)).obj A),
      Function.Injective (SmoothRep.hom j0) :=
    ⟨(kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ IU)).map E.hom,
      (SmoothRep.equivOfIso ((kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ IU)).mapIso E)).injective⟩
  have hfin : ((kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ IU)).obj
      (SmoothRep.pullback (kW) P.obj)).HasFiniteLength :=
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective j0 hj0 hfinInd
  -- the words
  obtain ⟨W, hW, hWsc, hWdef, hcount⟩ := kpProduct_uniformJacquet_words hd mU a Nat.zero_lt_two (SP)
    (kpPairCoarseRefinement_length_pos hp hq hd) hCU mB mᵢ m₀
    (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
      (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (kpPair_rank_sum p q d) x y) ω τ hτ
    (kpPairFineFamily (KK) H c ε D hp hq hd lam) ωᵢ hInner
    (fun k => zl (Fin.cast (kpPairCoarse_flatten_length hp hq hd) k))
    (fun k => coverScalarPower_action_of_heq (K := KK) (H := H) (c := c) (D := D) (ε := ε) a
      (kpPairCoarse_flatten_size hp hq hd k) (heq_kpPairFineFamily (KK) H c ε D hp hq hd lam k) _
      (hzl _))
    hYirr hvan P eP hfin
  -- the refined Jacquet module of `A` is the reading of `X`
  have hU : kpRootShape ((p + q) * d) (IU) = BU := kpRootShape_leviRootSubsetEquiv _ _
  obtain ⟨qA, hqA⟩ := kpLeviJacquet_hasInducingQuotient ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn
    hIJ A0 hA0 A hA' fA hfA
  have hYA : ((kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn hIJ).obj A).IsIrreducible :=
    SmoothRep.isIrreducible_of_iso (refinedCoveredFineJacquetKPLeviIso ((𝒢) ((p + q) * d))
      (D ((p + q) * d)) hn (BP) (SP) hIJ hC₀ hJ τ.obj)
      ((isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hYirr)
  have : ((kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn hIJ).obj
    A).representation.IsIrreducible := hYA
  have : A0.representation.IsIrreducible := hA0
  have hA0ne : Nontrivial A0 := CuspidalSupport.nontrivial_of_isIrreducible A0.representation
  have hqAinj : Function.Injective (SmoothRep.hom qA) := by
    refine (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom qA)).resolve_right ?_
    intro h0
    obtain ⟨w, hw⟩ := exists_ne (0 : A0)
    obtain ⟨v, rfl⟩ := hqA w
    apply hw
    rw [h0]
    rfl
  have eY := SmoothRep.mkIso (Representation.IntertwiningMap.ofBijective (SmoothRep.hom qA)
    ⟨hqAinj, hqA⟩)
  obtain ⟨X', hX', ⟨eX'⟩⟩ := exists_tensor_of_rootShape_eq (KK) hn H c ε D hA (IU)
    ((BP).flatten (SP)) (BU) hC₀ hU hCpos (show 0 < p + q by omega)
    (kpPairFineFamily (KK) H c ε D hp hq hd lam) (fun i => lam i)
    (heq_kpPairFineFamily_uniform (KK) H c ε D hp hq hd lam) m₀ mU ω X hX
  -- the length of the uniform Jacquet module
  have hlenP : repLength ((kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn
      (Finset.subset_univ IU)).obj (SmoothRep.pullback (kW) P.obj)).representation =
      (((p + q).choose p : ℕ) : ℕ∞) := by
    rw [repLength_congr (SmoothRep.equivOfIso ((kpLeviJacquet ((𝒢) ((p + q) * d))
      (D ((p + q) * d)) hn (Finset.subset_univ IU)).mapIso E))]
    have hsize : ∀ i, (kpRootShape ((p + q) * d) IU).size i = d := by
      have h : ∀ (C : BlockShape ((p + q) * d)), C = BU → ∀ i : Fin C.length, C.size i = d := by
        intro C h
        subst h
        intro i
        rfl
      exact h _ hU
    have hl := kpLeviJacquet_induction_uniform_length ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn
      hIJ (Finset.subset_univ JB) hd hsize A0 hc0 A
      (SmoothRep.isSubquotient_iff_exists.mpr ⟨A, fA, 𝟙 A, hfA, fun v => ⟨v, rfl⟩⟩) hYA
    rw [hl]
    have h₂ : (kpRootShape ((p + q) * d) JB).length = 2 := by rw [hJ]; rfl
    have hsz : ∀ (C : BlockShape ((p + q) * d)) (h : C = BP) (h₂ : C.length = 2),
        C.size (Fin.cast h₂.symm 0) = p * d ∧ C.size (Fin.cast h₂.symm 1) = q * d := by
      intro C h
      subst h
      intro h₂
      exact ⟨rfl, rfl⟩
    rw [card_kpWholeTargetRepresentatives_two_blocks hd hU h₂ (hsz _ hJ h₂).1 (hsz _ hJ h₂).2]
  refine ⟨A0, hA0, hc0, ⟨X', hX', ⟨eX'⟩⟩, hsubP, hlenP, hfin, W, hW, fun e i => ?_, fun e => ?_,
    hcount, ?_⟩
  · have h := hWsc e i
    have hcast : Fin.cast (kpPairCoarse_flatten_length hp hq hd)
        (Fin.cast (by rw [hCU]; rfl) (e i)) = e i := Fin.ext rfl
    rw [hcast] at h
    exact h
  · have htn := kpUniformPermutationLift_normalizes hd ((𝒢) ((p + q) * d)) e
    have hτc := IsGenuineMetaplecticTensorProduct.uniform_permutation (hd := hd)
      (σ := (𝒢) ((p + q) * d)) (D := D ((p + q) * d)) (hn := hn) (ε := ε) (K := (KK) d) (H := H)
      (c := c) (m := mU) (hexp := hA) (hk := show 0 < p + q by omega) (D₀ := D d)
      (fun i => lam i) ω X' hX' e (kpUniformPermutationLift hd ((𝒢) ((p + q) * d)) e)
      (projection_kpUniformPermutationLift hd _ e) htn
    refine ⟨kpGenuineLeviConjugate (BU) ((𝒢) ((p + q) * d)) (D ((p + q) * d)) ε
      (kpUniformPermutationLift hd ((𝒢) ((p + q) * d)) e) htn X', hτc, ⟨?_⟩⟩
    rw [hWdef hIJ e]
    exact (conjugationFunctor (kpUniformPermutationLift hd ((𝒢) ((p + q) * d)) e)
      (kpUniformPermutationLift_normalizes_standard hd ((𝒢) ((p + q) * d)) e)).mapIso
        (eY ≪≫ eX') ≪≫ (kpShapeLeviConjugationIso ((𝒢) ((p + q) * d)) (D ((p + q) * d)) (IU) hU
          (kpUniformPermutationLift hd ((𝒢) ((p + q) * d)) e) htn
          (kpUniformPermutationLift_normalizes_standard hd ((𝒢) ((p + q) * d)) e) X'.obj).symm
  · intro T hT j hj
    obtain ⟨jT, hjT⟩ : ∃ jT : (kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn
        (Finset.subset_univ IU)).obj (SmoothRep.pullback (kW) T.obj) ⟶
        (kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ IU)).obj
          (SmoothRep.pullback (kW) P.obj), Function.Injective (SmoothRep.hom jT) :=
      ⟨(kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ IU)).map
        ((SmoothRep.pullbackFunctor (kW)).map j),
        ExactSmoothTransport.map_injective _
          (kpLeviJacquet_isExact ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn _) _ hj⟩
    have hfinT := Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective jT hjT hfin
    refine ⟨hfinT, ?_⟩
    have h1 := kpProduct_uniformJacquet_one_le_count_of_injective hd mU a Nat.zero_lt_two (SP)
      (kpPairCoarseRefinement_length_pos hp hq hd) hCU mB mᵢ m₀
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (kpPair_rank_sum p q d) x y) ω τ hτ
      (kpPairFineFamily (KK) H c ε D hp hq hd lam) ωᵢ hInner
      (fun k => zl (Fin.cast (kpPairCoarse_flatten_length hp hq hd) k))
      (fun k => coverScalarPower_action_of_heq (K := KK) (H := H) (c := c) (D := D) (ε := ε) a
        (kpPairCoarse_flatten_size hp hq hd k) (heq_kpPairFineFamily (KK) H c ε D hp hq hd lam k)
        _ (hzl _))
      hYirr P eP T hT j hj hfinT
    have hzl' : (fun i => zl (Fin.cast (kpPairCoarse_flatten_length hp hq hd)
        (Fin.cast (by rw [hCU]; rfl) i))) = zl := funext fun i => congrArg zl (Fin.ext rfl)
    rw [hzl'] at h1
    exact h1

end KPFamily

end Langlands.KazhdanPatterson
