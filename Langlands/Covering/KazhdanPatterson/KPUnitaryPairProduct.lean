import Langlands.Covering.KazhdanPatterson.KPPairProductWords
import Langlands.Covering.KazhdanPatterson.KPPairDecomposition

/-! # Irreducibility of a semisimple product with a word of multiplicity one -/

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

variable {p q d : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)

local notation "NN" => ((p + q) * d)
local notation "BU" => BlockShape.uniform (p + q) d hd
local notation "IU" => BlockShape.leviRootSubsetEquiv ((p + q) * d) (BlockShape.uniform (p + q) d hd)
local notation "BP" => kpPairCoarseShape hp hq hd
local notation "SP" => kpPairCoarseRefinement hp hq hd
local notation "CP" => (kpPairCoarseShape hp hq hd).flatten (kpPairCoarseRefinement hp hq hd)
local notation "JB" => BlockShape.leviRootSubsetEquiv ((p + q) * d) (kpPairCoarseShape hp hq hd)
local notation "kW" => kpWholeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d))

set_option maxHeartbeats 8000000 in
open Classical in
include hζ hH hψ in
/-- **A semisimple product with a word of multiplicity one is irreducible.** Let `P` be a product
of `(x, y)` as in `kpPairProduct_words`. If the representation underlying `P` is semisimple and
at most one pair shuffle `e` satisfies `zl ∘ e = zl`, then `P` is irreducible: two irreducible
subrepresentations with zero intersection would both carry the word `zl`, which occurs at most
once in the uniform Jacquet module of `P`. -/
theorem kpPairProduct_isIrreducible_of_semisimple
    (lam : Fin (p + q) → KPFamilyRep (KK) H c ε D d)
    (hlamq : ∀ i, letI := (D d).topology;
      IsKPQuasicuspidal ((𝒢) d) (D d) hn (lam i).obj.representation)
    (x : KPFamilyRep (KK) H c ε D (p * d)) (y : KPFamilyRep (KK) H c ε D (q * d))
    (hx : letI := (D (p * d)).topology; x.obj.IsIrreducible)
    (hy : letI := (D (q * d)).topology; y.obj.IsIrreducible)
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
    (mU : KPShapeComparison (K := KK) (H := H) (c := c) (BU)) (a : Fˣ) (zl : Fin (p + q) → ℂ)
    (hzl : ∀ i, letI := (D d).topology; ∀ v : (lam i).obj,
      (lam i).obj.representation (coverScalarPower ((𝒢) d) n a) v = zl i • v)
    (hcard : (Finset.univ.filter (fun e : Equiv.Perm (Fin (p + q)) =>
      IsKPUniformBlockShuffle hd (BlockShape.leviRootSubsetEquiv ((p + q) * d) (BP)) e.symm ∧
        ∀ i, zl (e i) = zl i)).card ≤ 1)
    (ω : Subgroup.center ((𝒢) ((p + q) * d)).Extension →* ℂˣ)
    (P : KPFamilyRep (KK) H c ε D ((p + q) * d))
    (hP : IsKPInducedProduct hn hA (KK) H c D ε (BP) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (kpPair_rank_sum p q d) x y) ω P)
    (hss : letI := (D ((p + q) * d)).topology;
      Representation.IsSemisimpleRepresentation P.obj.representation) :
    letI := (D ((p + q) * d)).topology; P.obj.IsIrreducible := by
  let : TopologicalSpace ((𝒢) ((p + q) * d)).Extension := (D ((p + q) * d)).topology
  let : IsTopologicalGroup ((𝒢) ((p + q) * d)).Extension := (D ((p + q) * d)).isTopologicalGroup
  obtain ⟨A0, hA0, hc0, -, hsubP, hlenP, hfin, W, hW, hWsc, -, hcount, hPCL⟩ :=
    kpPairProduct_words hζ H hH hn hA c hc ψ hψ D ε hp hq hd kpMetaplecticTensorJacquetLength lam
      hlamq x y hx hy mx ωx hJx my ωy hJy mU a zl hzl ω P hP
  -- the word `zl` occurs at most once
  have h1 : SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU a zl) ⟨_, hfin⟩ ≤ 1 := by
    refine (hcount _).trans ?_
    have hsub : Finset.univ.filter (fun e : Equiv.Perm (Fin (p + q)) =>
        IsKPUniformBlockShuffle hd (BlockShape.leviRootSubsetEquiv ((p + q) * d) (BP)) e.symm ∧
          (kpScalarWordClass (D := D) hd mU a zl) (SmoothRep.irreducibleIsoClass (W e) (hW e))) ⊆
        Finset.univ.filter (fun e : Equiv.Perm (Fin (p + q)) =>
          IsKPUniformBlockShuffle hd (BlockShape.leviRootSubsetEquiv ((p + q) * d) (BP)) e.symm ∧
            ∀ i, zl (e i) = zl i) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨hs, hq'⟩ := he
      refine ⟨hs, fun i => ?_⟩
      have : (W e).representation.IsIrreducible := hW e
      have hne := CuspidalSupport.nontrivial_of_isIrreducible (W e).representation
      exact HasKPScalarAt.eq_of_nontrivial hd mU a (hWsc e i) (hq' i)
    exact_mod_cast (Finset.card_le_card hsub).trans hcard
  -- `P` is nonzero and has an irreducible subrepresentation
  have hPfin : P.obj.HasFiniteLength := hP.hasFiniteLength
  have hPne : Nontrivial P.obj := by
    by_contra hn0
    have : Subsingleton P.obj := not_nontrivial_iff_subsingleton.mp hn0
    have : Subsingleton (SmoothRep.pullback (kW) P.obj) := (inferInstance : Subsingleton P.obj)
    have hz := ExactFunctorIrreducibility.obj_subsingleton
      (kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ (IU)))
      (kpLeviJacquet_isExact ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn _)
      (SmoothRep.pullback (kW) P.obj)
    have h0 := (repLength_eq_zero_iff (ρ := ((kpLeviJacquet ((𝒢) ((p + q) * d))
      (D ((p + q) * d)) hn (Finset.subset_univ (IU))).obj
        (SmoothRep.pullback (kW) P.obj)).representation)).mpr hz
    rw [hlenP] at h0
    have hpos : 0 < (p + q).choose p := Nat.choose_pos (by omega)
    exact absurd (by exact_mod_cast h0 : (p + q).choose p = 0) (by omega)
  obtain ⟨R1, hR1, j1, hj1⟩ :=
    Classification.SegmentHeadSupport.exists_irreducible_subrepresentation hPfin
  by_contra hnirr
  have hj1s : ¬ Function.Surjective (SmoothRep.hom j1) := fun hs => hnirr
    (SmoothRep.isIrreducible_of_iso
      (SmoothRep.mkIso (Representation.IntertwiningMap.ofBijective (SmoothRep.hom j1) ⟨hj1, hs⟩))
      hR1)
  -- a second irreducible subrepresentation, in a complement of the first
  obtain ⟨S, hS⟩ := exists_isCompl (SmoothRep.hom j1).range
  have hSne : S ≠ ⊥ := by
    intro hS0
    apply hj1s
    intro v
    have hv : v ∈ ((SmoothRep.hom j1).range ⊔ S) := by rw [hS.sup_eq_top]; trivial
    rw [hS0, sup_bot_eq] at hv
    exact hv
  have hSfin : (SmoothRep.subrepresentation P.obj S).HasFiniteLength :=
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective _
      (SmoothRep.subtype_injective P.obj S) hPfin
  have hSnt : Nontrivial (SmoothRep.subrepresentation P.obj S) := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h => hSne (Subrepresentation.toSubmodule_injective h))
    exact ⟨⟨⟨w, hw⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨R2, hR2, j2', hj2'⟩ :=
    Classification.SegmentHeadSupport.exists_irreducible_subrepresentation hSfin
  let j2 := j2' ≫ SmoothRep.subtype P.obj S
  have hj2 : Function.Injective (SmoothRep.hom j2) :=
    (SmoothRep.subtype_injective P.obj S).comp hj2'
  let T1 : KPFamilyRep (KK) H c ε D ((p + q) * d) :=
    ⟨R1, GenuineSmoothRep.property_of_injective _ ε j1 hj1 P.property⟩
  let T2 : KPFamilyRep (KK) H c ε D ((p + q) * d) :=
    ⟨R2, GenuineSmoothRep.property_of_injective _ ε j2 hj2 P.property⟩
  obtain ⟨hfin1, hc1⟩ := hPCL T1 hR1 j1 hj1
  obtain ⟨hfin2, hc2⟩ := hPCL T2 hR2 j2 hj2
  -- the quotient by the first subrepresentation
  have hE := Derivative.LevelCalculus.isShortExact_mkQ j1 hj1
  have hE' := Derivative.LevelCalculus.isShortExact_map
    (kpLeviJacquet_isExact ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (Finset.subset_univ (IU)))
    (show Derivative.LevelCalculus.IsShortExact ((SmoothRep.pullbackFunctor (kW)).map j1)
      ((SmoothRep.pullbackFunctor (kW)).map (SmoothRep.mkQ P.obj (SmoothRep.hom j1).range)) from
      ⟨hE.injective, hE.surjective, hE.exact⟩)
  have hfinq : ((kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn
      (Finset.subset_univ (IU))).obj (SmoothRep.pullback (kW)
        (SmoothRep.quotient P.obj (SmoothRep.hom j1).range))).HasFiniteLength :=
    IsFiniteLength.of_surjective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
      (SmoothRep.hom ((kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn
        (Finset.subset_univ (IU))).map ((SmoothRep.pullbackFunctor (kW)).map
          (SmoothRep.mkQ P.obj (SmoothRep.hom j1).range))))) hfin hE'.surjective
  have hsplit := SmoothRep.ClassCount.count_shortExact (kpScalarWordClass (D := D) hd mU a zl)
    ⟨_, hfin1⟩ ⟨_, hfin⟩ ⟨_, hfinq⟩ _ _ ⟨hE'.injective, hE'.surjective, hE'.exact⟩
  -- the second subrepresentation embeds in the quotient
  have hinj : Function.Injective
      (SmoothRep.hom (j2 ≫ SmoothRep.mkQ P.obj (SmoothRep.hom j1).range)) := by
    intro u v huv
    apply hj2
    have hker : SmoothRep.hom j2 u - SmoothRep.hom j2 v ∈ LinearMap.ker
        (SmoothRep.hom (SmoothRep.mkQ P.obj (SmoothRep.hom j1).range)).toLinearMap := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr huv
    rw [← hE.exact] at hker
    have hS' : SmoothRep.hom j2 u - SmoothRep.hom j2 v ∈ S.toSubmodule :=
      S.toSubmodule.sub_mem ((SmoothRep.hom j2') u).property ((SmoothRep.hom j2') v).property
    have hbot := congrArg Subrepresentation.toSubmodule hS.inf_eq_bot
    rw [Subrepresentation.toSubmodule_inf] at hbot
    have hmem : SmoothRep.hom j2 u - SmoothRep.hom j2 v ∈
        (SmoothRep.hom j1).range.toSubmodule ⊓ S.toSubmodule := ⟨hker, hS'⟩
    rw [hbot] at hmem
    exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hmem)
  have hc2q := SmoothRep.ClassCount.count_le_of_injective (kpScalarWordClass (D := D) hd mU a zl)
    ⟨_, hfin2⟩ ⟨_, hfinq⟩
    (SmoothRep.hom ((kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn
      (Finset.subset_univ (IU))).map ((SmoothRep.pullbackFunctor (kW)).map
        (j2 ≫ SmoothRep.mkQ P.obj (SmoothRep.hom j1).range))))
    (ExactSmoothTransport.map_injective (kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn
      (Finset.subset_univ (IU)))
      (kpLeviJacquet_isExact ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn _)
      ((SmoothRep.pullbackFunctor (kW)).map (j2 ≫ SmoothRep.mkQ P.obj (SmoothRep.hom j1).range))
      hinj)
  omega

end KPFamily

end Langlands.KazhdanPatterson
