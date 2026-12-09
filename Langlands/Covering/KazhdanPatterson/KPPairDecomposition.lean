import Langlands.Covering.KazhdanPatterson.KPPairProductWords
import Langlands.Covering.KazhdanPatterson.KPNestedJacquetTensor
import Langlands.Covering.KazhdanPatterson.KPRefinedInductionConstituents
import Langlands.Covering.KazhdanPatterson.KPUniformJacquetLengthTwo
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorJacquetLengthProof
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSupportReduction
import Langlands.Representation.Aubert.General.SharpCuspidalSeriesReduction

/-! # An irreducible representation with a tensor uniform Jacquet module embeds in a product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape permutation)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

section Pullback

variable {G G' : Type u} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

/-- A morphism between the pullbacks of two representations along an isomorphism of
topological groups, read as a morphism between the representations (same underlying map). -/
def homOfPullback (e : G' ≃ₜ* G) {A X : SmoothRep.{0, u, u} ℂ G}
    (φ : SmoothRep.pullback e A ⟶ SmoothRep.pullback e X) : A ⟶ X :=
  SmoothRep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap A.representation
    X.representation (SmoothRep.hom φ).toLinearMap (fun g v => by
      have h := Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom φ) (e.symm g) v
      change (SmoothRep.hom φ) (A.representation (e (e.symm g)) v) =
        X.representation (e (e.symm g)) ((SmoothRep.hom φ) v) at h
      rw [e.apply_symm_apply] at h
      exact h))

/-- The morphism read off from a morphism of pullbacks has the same underlying map. -/
theorem homOfPullback_apply (e : G' ≃ₜ* G) {A X : SmoothRep.{0, u, u} ℂ G}
    (φ : SmoothRep.pullback e A ⟶ SmoothRep.pullback e X) (v : A) :
    SmoothRep.hom (homOfPullback e φ) v = SmoothRep.hom φ v := rfl

/-- A surjective morphism between the pullbacks of two representations along an isomorphism of
topological groups comes from a surjective morphism between the representations. -/
theorem exists_surjective_of_pullback (e : G' ≃ₜ* G) {A X : SmoothRep.{0, u, u} ℂ G}
    (φ : SmoothRep.pullback e A ⟶ SmoothRep.pullback e X)
    (hφ : Function.Surjective (SmoothRep.hom φ)) :
    ∃ φ₀ : A ⟶ X, Function.Surjective (SmoothRep.hom φ₀) :=
  ⟨homOfPullback e φ, hφ⟩

/-- Representations with isomorphic pullbacks along an isomorphism of topological groups are
isomorphic. -/
theorem nonempty_iso_of_pullback (e : G' ≃ₜ* G) {A X : SmoothRep.{0, u, u} ℂ G}
    (i : SmoothRep.pullback e A ≅ SmoothRep.pullback e X) : Nonempty (A ≅ X) :=
  ⟨SmoothRep.mkIso (Representation.IntertwiningMap.ofBijective (SmoothRep.hom (homOfPullback e i.hom))
    ⟨(SmoothRep.equivOfIso i).injective, (SmoothRep.equivOfIso i).surjective⟩)⟩

end Pullback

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
include hζ hH hψ in
/-- **Decomposition of an irreducible representation with a tensor uniform Jacquet module.** Let
`T` be an irreducible genuine representation of rank `(p + q) d` whose normalized Jacquet module
along the uniform shape is a metaplectic tensor product of the irreducible quasicuspidal letters
`lam 0, …, lam (p + q - 1)`. Then `T` is a subrepresentation of a product `x × y` of irreducible
genuine `x` and `y` of ranks `p d` and `q d`, whose normalized Jacquet modules along the uniform
shapes are metaplectic tensor products of the first `p` and of the last `q` letters. -/
theorem kpPair_decomposition
    (T : KPFamilyRep (KK) H c ε D ((p + q) * d))
    (hT : letI := (D ((p + q) * d)).topology; T.obj.IsIrreducible)
    (lam : Fin (p + q) → KPFamilyRep (KK) H c ε D d)
    (hlam : ∀ i, letI := (D d).topology; (lam i).obj.IsIrreducible)
    (hlamq : ∀ i, letI := (D d).topology;
      IsKPQuasicuspidal ((𝒢) d) (D d) hn (lam i).obj.representation)
    (mU : KPShapeComparison (K := KK) (H := H) (c := c) (BU))
    (ω₀ : Subgroup.center ((𝒢) ((p + q) * d)).Extension →* ℂˣ)
    (hJ : IsGenuineMetaplecticTensorProduct (BU) n ((𝒢) ((p + q) * d)) hn (D ((p + q) * d)) ε
      (fun i => (KK) ((BU).size i)) H c mU hA (fun i => D ((BU).size i))
      (show 0 < p + q by omega) (fun i => lam i) ω₀
      ((kpNormalizedJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (BU)).obj T)) :
    ∃ (x : KPFamilyRep (KK) H c ε D (p * d)) (y : KPFamilyRep (KK) H c ε D (q * d)),
      (letI := (D (p * d)).topology; x.obj.IsIrreducible) ∧
      (letI := (D (q * d)).topology; y.obj.IsIrreducible) ∧
      (∀ mx : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform p d hd),
        ∃ ωx : Subgroup.center ((𝒢) (p * d)).Extension →* ℂˣ,
          IsGenuineMetaplecticTensorProduct (BlockShape.uniform p d hd) n ((𝒢) (p * d)) hn
            (D (p * d)) ε (fun i => (KK) ((BlockShape.uniform p d hd).size i)) H c mx hA
            (fun i => D ((BlockShape.uniform p d hd).size i)) hp
            (fun j => lam ⟨j, by have := j.isLt; change (j : ℕ) < p at this; omega⟩) ωx
            ((kpNormalizedJacquet ((𝒢) (p * d)) (D (p * d)) hn ε
              (BlockShape.uniform p d hd)).obj x)) ∧
      (∀ my : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform q d hd),
        ∃ ωy : Subgroup.center ((𝒢) (q * d)).Extension →* ℂˣ,
          IsGenuineMetaplecticTensorProduct (BlockShape.uniform q d hd) n ((𝒢) (q * d)) hn
            (D (q * d)) ε (fun i => (KK) ((BlockShape.uniform q d hd).size i)) H c my hA
            (fun i => D ((BlockShape.uniform q d hd).size i)) hq
            (fun j => lam ⟨p + j, by have := j.isLt; change (j : ℕ) < q at this; omega⟩) ωy
            ((kpNormalizedJacquet ((𝒢) (q * d)) (D (q * d)) hn ε
              (BlockShape.uniform q d hd)).obj y)) ∧
      ∃ (ω : Subgroup.center ((𝒢) ((p + q) * d)).Extension →* ℂˣ)
        (P : KPFamilyRep (KK) H c ε D ((p + q) * d)),
        IsKPInducedProduct hn hA (KK) H c D ε (BP) Nat.zero_lt_two
          (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
            (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (kpPair_rank_sum p q d) x y) ω P ∧
        (letI := (D ((p + q) * d)).topology; T.obj.IsSubrepresentation P.obj) := by
  classical
  let : TopologicalSpace ((𝒢) ((p + q) * d)).Extension := (D ((p + q) * d)).topology
  let : IsTopologicalGroup ((𝒢) ((p + q) * d)).Extension := (D ((p + q) * d)).isTopologicalGroup
  have hNpos : 0 < (p + q) * d := Nat.mul_pos (by omega) hd
  have hCU := kpPairCoarse_flatten_eq hp hq hd
  have hCpos : 0 < (CP).length := by
    rw [kpPairCoarse_flatten_length]; omega
  have key : ∀ (C : BlockShape ((p + q) * d)) (h : C = BU)
      (fam : ∀ k : Fin C.length, KPFamilyRep (KK) H c ε D (C.size k)),
      HEq fam (fun i : Fin (BU).length => lam i) →
      ∀ (mC : KPShapeComparison (K := KK) (H := H) (c := c) C) (hpos : 0 < C.length),
      IsGenuineMetaplecticTensorProduct C n ((𝒢) ((p + q) * d)) hn (D ((p + q) * d)) ε
        (fun k => (KK) (C.size k)) H c mC hA (fun k => D (C.size k)) hpos fam ω₀
        ((kpNormalizedJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε C).obj T) := by
    intro C h
    subst h
    intro fam hfam mC hpos
    obtain rfl := eq_of_heq hfam
    exact (isGenuineMetaplecticTensorProduct_iff_of_comparison (BU) n ((𝒢) ((p + q) * d)) hn
      (D ((p + q) * d)) ε (fun i => (KK) ((BU).size i)) H c mC mU hA
      (fun i => D ((BU).size i)) hpos _ ω₀ _).mpr hJ
  have hJC := key (CP) hCU (kpPairFineFamily (KK) H c ε D hp hq hd lam)
    (heq_kpPairFineFamily_uniform (KK) H c ε D hp hq hd lam)
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hNpos (CP)) hCpos
  have : ((kpNormalizedJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (CP)).obj
      T).obj.representation.IsIrreducible := hJC.1
  have hJCne : Nontrivial ((kpNormalizedJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε
      (CP)).obj T).obj := CuspidalSupport.nontrivial_of_isIrreducible
    ((kpNormalizedJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (CP)).obj T).obj.representation
  have hsub : T.obj.IsSubrepresentation ((kpNormalizedInduction ((𝒢) ((p + q) * d))
      (D ((p + q) * d)) hn ε (CP)).obj
      ((kpNormalizedJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (CP)).obj T)).obj := by
    refine isSubrepresentation_kpNormalizedInduction_of_jacquet_hom ((𝒢) ((p + q) * d))
      (D ((p + q) * d)) hn ε (CP) T hT _ (𝟙 _) ?_
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : ((kpNormalizedJacquet ((𝒢) ((p + q) * d))
      (D ((p + q) * d)) hn ε (CP)).obj T).obj)
    apply hv
    exact LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h0) v
  obtain ⟨Y, hYirr, hYsq, hsubY⟩ :=
    exists_irreducible_subquotient_refinedCoveredInduction_of_isSubrepresentation (KK) H c hn D ε
      (BP) (SP) ω₀ ((kpNormalizedJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (CP)).obj T)
      hJC.1 hJC.2.1 T hT hsub
  have hYadm := leviPreimage_isAdmissible_of_isIrreducible ((𝒢) ((p + q) * d)) (D ((p + q) * d))
    hn (BP) Y.obj hYirr
  obtain ⟨π, ωY, hπ, hYt⟩ := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible (BP) n
    ((𝒢) ((p + q) * d)) hn (D ((p + q) * d)) ε (fun i => (KK) ((BP).size i)) H c
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hNpos (BP)) hA
    (fun i => D ((BP).size i)) Nat.zero_lt_two Y hYirr hYadm
  -- the two factors and the product
  have hfam : blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
      (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (kpPair_rank_sum p q d)
      (π ⟨0, Nat.zero_lt_two⟩) (π ⟨1, Nat.one_lt_two⟩) = π := by
    funext i
    obtain ⟨_ | _ | j, hj⟩ := i
    · rfl
    · rfl
    · exact absurd hj (by change ¬ j + 1 + 1 < 2; omega)
  have hprod : IsKPInducedProduct hn hA (KK) H c D ε (BP) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos hp hd) (Nat.mul_pos hq hd) (kpPair_rank_sum p q d)
        (π ⟨0, Nat.zero_lt_two⟩) (π ⟨1, Nat.one_lt_two⟩)) ωY
      ((kpNormalizedInduction ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (BP)).obj Y) := by
    rw [hfam]
    exact ⟨_, Y, hYt, ⟨Iso.refl _⟩⟩
  -- readings on standard covered Levis
  have hU : kpRootShape ((p + q) * d) (IU) = BU := kpRootShape_leviRootSubsetEquiv _ _
  have hC₀ : kpRootShape ((p + q) * d) (IU) = CP := hU.trans hCU.symm
  have hJ' : kpRootShape ((p + q) * d) (JB) = BP := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : IU ⊆ JB := by
    have h := leviRootSubsetEquiv_flatten_subset (BP) (SP)
    rw [hCU] at h
    exact h
  -- `Y` is a quotient of the Jacquet module of `T`
  obtain ⟨ι, hι⟩ := hsubY
  obtain ⟨qY, hqY⟩ := kpNormalizedJacquet_hasInducingQuotient ((𝒢) ((p + q) * d))
    (D ((p + q) * d)) hn (BP) ε T Y hT hYirr (SmoothRep.hom ι) hι
  -- a surjection from the Jacquet module of `T` onto the refined Jacquet module of `Y`
  obtain ⟨st⟩ := (kpLeviParabolicStages F ((p + q) * d) n ((𝒢) ((p + q) * d)) (D ((p + q) * d))
    hn).1 (IU) (JB) Finset.univ hIJ (Finset.subset_univ (JB))
  obtain ⟨q', hq'⟩ : ∃ q' : (kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn
      (Finset.subset_univ (JB))).obj (SmoothRep.pullback (kW) T.obj) ⟶
      SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)) (JB) hJ') Y.obj,
      Function.Surjective (SmoothRep.hom q') :=
    ⟨(kpNormalizedJacquetShapeIso ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (JB) hJ' T).inv ≫
      (SmoothRep.pullbackFunctor (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)) (JB)
        hJ')).map qY,
      hqY.comp (SmoothRep.hom_hom_surjective (kpNormalizedJacquetShapeIso ((𝒢) ((p + q) * d))
        (D ((p + q) * d)) hn ε (JB) hJ' T).symm)⟩
  obtain ⟨s1, hs1⟩ : ∃ s1 : SmoothRep.pullback
      (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)) (IU) hC₀)
      ((kpNormalizedJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (CP)).obj T).obj ⟶
      SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)) (IU) hC₀)
        ((refinedCoveredFineJacquetFunctor (BP) (SP) ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn).obj
          Y.obj), Function.Surjective (SmoothRep.hom s1) := by
    have a := kpNormalizedJacquetShapeIso ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (IU) hC₀ T
    have b := st.app (SmoothRep.pullback (kW) T.obj)
    have dd := refinedCoveredFineJacquetKPLeviIso ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (BP)
      (SP) hIJ hC₀ hJ' Y.obj
    have hc := Derivative.LevelCalculus.map_surjective_of_exact
      (kpLeviJacquet_isExact ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn hIJ) q' hq'
    exact ⟨a.hom ≫ b.inv ≫ (kpLeviJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn hIJ).map q' ≫
      dd.inv, (((SmoothRep.hom_hom_surjective dd.symm).comp hc).comp
        (SmoothRep.hom_hom_surjective b.symm)).comp (SmoothRep.hom_hom_surjective a)⟩
  obtain ⟨s0, hs0⟩ := exists_surjective_of_pullback _ s1 hs1
  -- the refined Jacquet module of `Y` is nonzero (uniform cuspidal detection)
  have : Y.obj.representation.IsIrreducible := hYirr
  have hYne : Nontrivial Y.obj := CuspidalSupport.nontrivial_of_isIrreducible Y.obj.representation
  have hcusp : IsKPStandardCuspidal ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (IU)
      (SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)) (IU) hC₀)
        ((kpNormalizedJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (CP)).obj T).obj) :=
    isKPStandardCuspidal_of_shape _ _ hn (IU) hC₀ _
      (kpMetaplecticTensor_quasicuspidal (hτ := hJC) (hFactors := fun k =>
        isKPQuasicuspidal_rankCastRep _ (hlamq _)))
  have hsqY := CuspidalSupportReduction.isSubquotient_pullback_iso
    (kpShapeLeviEquiv ((𝒢) ((p + q) * d)) (D ((p + q) * d)) (JB) hJ') hYsq
    (refinedCoveredInductionKPLeviIso ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (BP) (SP) hIJ hC₀
      hJ' ((kpNormalizedJacquet ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn ε (CP)).obj T).obj)
  have hsize : ∀ (C : BlockShape ((p + q) * d)), C = BU → ∀ i : Fin C.length, C.size i = d := by
    intro C h
    subst h
    intro i
    rfl
  have hnt := KPCuspidalInductionSubquotient.uniformJacquet_nontrivial ((𝒢) ((p + q) * d))
    (D ((p + q) * d)) hn hd (hsize _ hU) ⟨_, hcusp, hsqY⟩ _
    (SmoothRep.isSubquotient_self _) hYne
  have hRne : Nontrivial ((refinedCoveredFineJacquetFunctor (BP) (SP) ((𝒢) ((p + q) * d))
      (D ((p + q) * d)) hn).obj Y.obj) :=
    @Equiv.nontrivial _ _ (SmoothRep.equivOfIso (refinedCoveredFineJacquetKPLeviIso
      ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn (BP) (SP) hIJ hC₀ hJ' Y.obj)).toLinearEquiv.toEquiv
      hnt
  -- hence it is isomorphic to the Jacquet module of `T`
  have hs0inj : Function.Injective (SmoothRep.hom s0) := by
    refine (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom s0)).resolve_right ?_
    intro h0
    obtain ⟨w, hw⟩ := exists_ne (0 : (refinedCoveredFineJacquetFunctor (BP) (SP)
      ((𝒢) ((p + q) * d)) (D ((p + q) * d)) hn).obj Y.obj)
    obtain ⟨v, rfl⟩ := hs0 w
    apply hw
    rw [h0]
    rfl
  have eX := (SmoothRep.mkIso (Representation.IntertwiningMap.ofBijective (SmoothRep.hom s0)
    ⟨hs0inj, hs0⟩)).symm
  -- the Jacquet modules of the two factors
  have hL := kpMetaplecticTensorJacquetLength F n hζ hn hA H hH c hc ψ hψ D ε (BP)
    Nat.zero_lt_two (SP) (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hNpos (BP)) π ωY Y
    hπ hYt
  have hfac : KPTensorFactorsFor hn hA (KK) H c D ε :=
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε
  have hlamC : ∀ k, letI := (D ((CP).size k)).topology
      (kpPairFineFamily (KK) H c ε D hp hq hd lam k).obj.IsIrreducible := fun k =>
    kpFamilyRep_property_of_heq (KK) H c ε D
      (fun s x => letI := (D s).topology; x.obj.IsIrreducible)
      (kpPairCoarse_flatten_size hp hq hd k).symm
      (heq_kpPairFineFamily (KK) H c ε D hp hq hd lam k).symm (hlam _)
  have hfact := kpNestedJacquet_isGenuineMetaplecticTensorProduct hfac
    (fun s hs C => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C)
    (fun _ _ _ _ => rfl) hNpos (BP) Nat.zero_lt_two (SP)
    (kpPairCoarseRefinement_length_pos hp hq hd) hCpos π hπ
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hNpos (BP)) ωY Y hYt hL
    (kpPairFineFamily (KK) H c ε D hp hq hd lam) hlamC
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hNpos (CP)) ω₀ _ hJC eX
  have hn0 := eq_of_heq (heq_nested_kpPairFineFamily_zero (KK) H c ε D hp hq hd lam)
  have hn1 := eq_of_heq (heq_nested_kpPairFineFamily_one (KK) H c ε D hp hq hd lam)
  refine ⟨π ⟨0, Nat.zero_lt_two⟩, π ⟨1, Nat.one_lt_two⟩, hπ _, hπ _, fun mx => ?_, fun my => ?_,
    ωY, _, hprod, ⟨ι, hι⟩⟩
  · have h := hfact ⟨0, Nat.zero_lt_two⟩ mx
    rw [hn0] at h
    exact h
  · have h := hfact ⟨1, Nat.one_lt_two⟩ my
    rw [hn1] at h
    exact h

omit [NeZero n] in
/-- The uniform Jacquet module of a product of two irreducible quasicuspidal representations of
rank `d` has length two. -/
theorem kpUniformPair_jacquet_length (u v : KPFamilyRep (KK) H c ε D d)
    (huq : letI := (D d).topology; IsKPQuasicuspidal ((𝒢) d) (D d) hn u.obj.representation)
    (hvq : letI := (D d).topology; IsKPQuasicuspidal ((𝒢) d) (D d) hn v.obj.representation)
    (ω' : Subgroup.center ((𝒢) (2 * d)).Extension →* ℂˣ) (P' : KPFamilyRep (KK) H c ε D (2 * d))
    (hP' : IsKPInducedProduct hn hA (KK) H c D ε (BlockShape.uniform 2 d hd) Nat.zero_lt_two
      (fun j => ![u, v] j) ω' P') :
    letI := (D (2 * d)).topology
    letI := (D (2 * d)).isTopologicalGroup
    repLength ((kpLeviJacquet ((𝒢) (2 * d)) (D (2 * d)) hn (Finset.subset_univ
      (BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.uniform 2 d hd)))).obj
      (SmoothRep.pullback (kpWholeLeviEquiv ((𝒢) (2 * d)) (D (2 * d))) P'.obj)).representation =
      2 := by
  let : TopologicalSpace ((𝒢) (2 * d)).Extension := (D (2 * d)).topology
  let : IsTopologicalGroup ((𝒢) (2 * d)).Extension := (D (2 * d)).isTopologicalGroup
  obtain ⟨m', τ', hτ', ⟨eP⟩⟩ := hP'
  have hU : kpRootShape (2 * d) (BlockShape.leviRootSubsetEquiv (2 * d)
      (BlockShape.uniform 2 d hd)) = BlockShape.uniform 2 d hd := kpRootShape_leviRootSubsetEquiv _ _
  have hc : IsKPStandardCuspidal ((𝒢) (2 * d)) (D (2 * d)) hn
      (BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.uniform 2 d hd))
      (SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) (2 * d)) (D (2 * d))
        (BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.uniform 2 d hd)) hU) τ'.obj) :=
    isKPStandardCuspidal_of_shape _ _ hn _ hU τ'.obj
      (kpMetaplecticTensor_quasicuspidal (hτ := hτ') (hFactors := fun j => by
        obtain ⟨_ | _ | k, hk⟩ := j
        · exact huq
        · exact hvq
        · exact absurd hk (by change ¬ k + 1 + 1 < 2; omega)))
  have hirr : (SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) (2 * d)) (D (2 * d))
      (BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.uniform 2 d hd)) hU) τ'.obj).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hτ'.1
  have hsize : ∀ i, (kpRootShape (2 * d) (BlockShape.leviRootSubsetEquiv (2 * d)
      (BlockShape.uniform 2 d hd))).size i = d := by
    have h : ∀ (C : BlockShape (2 * d)), C = BlockShape.uniform 2 d hd →
        ∀ i : Fin C.length, C.size i = d := by
      intro C h
      subst h
      intro i
      rfl
    exact h _ hU
  have hl := kpLeviJacquet_induction_uniform_length ((𝒢) (2 * d)) (D (2 * d)) hn
    (Finset.Subset.refl _) (Finset.subset_univ _) hd hsize _ hc _
    (SmoothRep.isSubquotient_iff_exists.mpr ⟨_,
      (kpLeviInduction_identityIso ((𝒢) (2 * d)) (D (2 * d)) hn _ _).inv, 𝟙 _,
      (SmoothRep.equivOfIso (kpLeviInduction_identityIso ((𝒢) (2 * d)) (D (2 * d)) hn _
        _).symm).injective, fun v => ⟨v, rfl⟩⟩)
    (SmoothRep.isIrreducible_of_iso (kpLeviJacquet_identityIso ((𝒢) (2 * d)) (D (2 * d)) hn _
      _).symm hirr)
  have E : SmoothRep.pullback (kpWholeLeviEquiv ((𝒢) (2 * d)) (D (2 * d))) P'.obj ≅
      (kpLeviInduction ((𝒢) (2 * d)) (D (2 * d)) hn (Finset.subset_univ _)).obj
        (SmoothRep.pullback (kpShapeLeviEquiv ((𝒢) (2 * d)) (D (2 * d))
          (BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.uniform 2 d hd)) hU) τ'.obj) :=
    (SmoothRep.pullbackFunctor (kpWholeLeviEquiv ((𝒢) (2 * d)) (D (2 * d)))).mapIso
      ((ObjectProperty.ι _).mapIso eP.symm) ≪≫
    kpNormalizedInductionShapeIso ((𝒢) (2 * d)) (D (2 * d)) hn ε _ hU τ'
  rw [repLength_congr (SmoothRep.equivOfIso ((kpLeviJacquet ((𝒢) (2 * d)) (D (2 * d)) hn
    (Finset.subset_univ _)).mapIso E)), hl]
  have h₂ : (kpRootShape ((1 + 1) * d) (BlockShape.leviRootSubsetEquiv (2 * d)
      (BlockShape.uniform 2 d hd))).length = 2 := by rw [hU]; rfl
  have hsz : (kpRootShape ((1 + 1) * d) (BlockShape.leviRootSubsetEquiv (2 * d)
      (BlockShape.uniform 2 d hd))).size (Fin.cast h₂.symm 0) = 1 * d ∧
      (kpRootShape ((1 + 1) * d) (BlockShape.leviRootSubsetEquiv (2 * d)
      (BlockShape.uniform 2 d hd))).size (Fin.cast h₂.symm 1) = 1 * d := by
    rw [one_mul]
    exact ⟨hsize _, hsize _⟩
  rw [card_kpWholeTargetRepresentatives_two_blocks (a := 1) (b := 1) hd hU h₂ hsz.1 hsz.2]
  rfl

end KPFamily

end Langlands.KazhdanPatterson
