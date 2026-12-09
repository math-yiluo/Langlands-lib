import Langlands.Covering.KazhdanPatterson.KPPairDecomposition

/-! # A product `x × y` whose uniform Jacquet words are `b c b'` and `b b' c` -/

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

variable {d : ℕ} (hd : 0 < d)

local notation "N3" => ((2 + 1) * d)
local notation "BU3" => BlockShape.uniform (2 + 1) d hd
local notation "IU3" =>
  BlockShape.leviRootSubsetEquiv ((2 + 1) * d) (BlockShape.uniform (2 + 1) d hd)
local notation "BP3" => kpPairCoarseShape (p := 2) (q := 1) Nat.two_pos Nat.one_pos hd
local notation "kW3" => kpWholeLeviEquiv ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d))
local notation "JU3" => kpLeviJacquet ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn
  (Finset.subset_univ (BlockShape.leviRootSubsetEquiv ((2 + 1) * d)
    (BlockShape.uniform (2 + 1) d hd)))

set_option maxHeartbeats 8000000 in
include hζ hH hψ in
/-- **No irreducible representation with a single word starting with an irreducible pair.** Let
`C` be an irreducible genuine representation of rank `3 d` whose uniform Jacquet module is a
metaplectic tensor product of irreducible quasicuspidal letters `lam' 0, lam' 1, lam' 2`. If every
product of `(lam' 0, lam' 1)` is irreducible, this is impossible: `C` embeds in a product `x × y`
with `x` of rank `2 d` having an irreducible tensor uniform Jacquet module, `x` embeds in the
irreducible product of `(lam' 0, lam' 1)`, whose uniform Jacquet module has length two. -/
theorem kp_false_of_single_word_irreducible_pair
    (C : KPFamilyRep (KK) H c ε D ((2 + 1) * d))
    (hC : letI := (D ((2 + 1) * d)).topology; C.obj.IsIrreducible)
    (lam' : Fin (2 + 1) → KPFamilyRep (KK) H c ε D d)
    (hlam' : ∀ i, letI := (D d).topology; (lam' i).obj.IsIrreducible)
    (hlamq' : ∀ i, letI := (D d).topology;
      IsKPQuasicuspidal ((𝒢) d) (D d) hn (lam' i).obj.representation)
    (mU : KPShapeComparison (K := KK) (H := H) (c := c) (BU3))
    (ωC : Subgroup.center ((𝒢) ((2 + 1) * d)).Extension →* ℂˣ)
    (hJC : IsGenuineMetaplecticTensorProduct (BU3) n ((𝒢) ((2 + 1) * d)) hn (D ((2 + 1) * d)) ε
      (fun i => (KK) ((BU3).size i)) H c mU hA (fun i => D ((BU3).size i))
      (show 0 < 2 + 1 by omega) (fun i => lam' i) ωC
      ((kpNormalizedJacquet ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn ε (BU3)).obj C))
    (hpair : ∀ (ω' : Subgroup.center ((𝒢) (2 * d)).Extension →* ℂˣ)
      (P' : KPFamilyRep (KK) H c ε D (2 * d)),
      IsKPInducedProduct hn hA (KK) H c D ε (BlockShape.uniform 2 d hd) Nat.zero_lt_two
        (fun j => ![lam' 0, lam' 1] j) ω' P' → letI := (D (2 * d)).topology; P'.obj.IsIrreducible) :
    False := by
  obtain ⟨x, -, hx, -, hJx, -, -⟩ := kpPair_decomposition hζ H hH hn hA c hc ψ hψ D ε
    (p := 2) (q := 1) Nat.two_pos Nat.one_pos hd C hC lam' hlam' hlamq' mU ωC hJC
  let : TopologicalSpace ((𝒢) (2 * d)).Extension := (D (2 * d)).topology
  let : IsTopologicalGroup ((𝒢) (2 * d)).Extension := (D (2 * d)).isTopologicalGroup
  obtain ⟨ωx, hJx'⟩ := hJx (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
    (Nat.mul_pos Nat.two_pos hd) (BlockShape.uniform 2 d hd))
  have hJxirr := hJx'.1
  have : ((kpNormalizedJacquet ((𝒢) (2 * d)) (D (2 * d)) hn ε
      (BlockShape.uniform 2 d hd)).obj x).obj.representation.IsIrreducible := hJxirr
  have hJxne := CuspidalSupport.nontrivial_of_isIrreducible ((kpNormalizedJacquet ((𝒢) (2 * d))
    (D (2 * d)) hn ε (BlockShape.uniform 2 d hd)).obj x).obj.representation
  -- `x` embeds in the product of its Jacquet module
  have hsub := isSubrepresentation_kpNormalizedInduction_of_jacquet_hom ((𝒢) (2 * d))
    (D (2 * d)) hn ε (BlockShape.uniform 2 d hd) x hx _ (𝟙 _) (by
      intro h0
      obtain ⟨v, hv⟩ := exists_ne (0 : ((kpNormalizedJacquet ((𝒢) (2 * d)) (D (2 * d)) hn ε
        (BlockShape.uniform 2 d hd)).obj x).obj)
      exact hv (LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h0) v))
  have hfam : (fun j : Fin (BlockShape.uniform 2 d hd).length =>
      lam' ⟨j, by have := j.isLt; change (j : ℕ) < 2 at this; omega⟩) =
      (fun j => ![lam' 0, lam' 1] j) := by
    funext j
    obtain ⟨_ | _ | k, hk⟩ := j
    · rfl
    · rfl
    · exact absurd hk (by change ¬ k + 1 + 1 < 2; omega)
  have hprod : IsKPInducedProduct hn hA (KK) H c D ε (BlockShape.uniform 2 d hd) Nat.zero_lt_two
      (fun j => ![lam' 0, lam' 1] j) ωx ((kpNormalizedInduction ((𝒢) (2 * d)) (D (2 * d)) hn ε
        (BlockShape.uniform 2 d hd)).obj ((kpNormalizedJacquet ((𝒢) (2 * d)) (D (2 * d)) hn ε
          (BlockShape.uniform 2 d hd)).obj x)) := by
    refine ⟨kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.two_pos hd)
      (BlockShape.uniform 2 d hd), (kpNormalizedJacquet ((𝒢) (2 * d)) (D (2 * d)) hn ε
        (BlockShape.uniform 2 d hd)).obj x, ?_, ⟨Iso.refl _⟩⟩
    have key : ∀ fam : (∀ i : Fin (BlockShape.uniform 2 d hd).length,
        KPFamilyRep (KK) H c ε D ((BlockShape.uniform 2 d hd).size i)),
        fam = (fun j => ![lam' 0, lam' 1] j) →
        IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n ((𝒢) (2 * d)) hn
          (D (2 * d)) ε (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c
          (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.two_pos hd)
            (BlockShape.uniform 2 d hd)) hA (fun i => D ((BlockShape.uniform 2 d hd).size i))
          Nat.zero_lt_two fam ωx ((kpNormalizedJacquet ((𝒢) (2 * d)) (D (2 * d)) hn ε
            (BlockShape.uniform 2 d hd)).obj x) →
        IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n ((𝒢) (2 * d)) hn
          (D (2 * d)) ε (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c
          (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos Nat.two_pos hd)
            (BlockShape.uniform 2 d hd)) hA (fun i => D ((BlockShape.uniform 2 d hd).size i))
          Nat.zero_lt_two (fun j => ![lam' 0, lam' 1] j) ωx ((kpNormalizedJacquet ((𝒢) (2 * d))
            (D (2 * d)) hn ε (BlockShape.uniform 2 d hd)).obj x) := by
      intro fam h hh
      subst h
      exact hh
    exact key _ hfam hJx'
  have hPirr := hpair ωx _ hprod
  -- so `x` is that product
  obtain ⟨ι, hι⟩ := hsub
  have : ((kpNormalizedInduction ((𝒢) (2 * d)) (D (2 * d)) hn ε
      (BlockShape.uniform 2 d hd)).obj ((kpNormalizedJacquet ((𝒢) (2 * d)) (D (2 * d)) hn ε
        (BlockShape.uniform 2 d hd)).obj x)).obj.representation.IsIrreducible := hPirr
  have : x.obj.representation.IsIrreducible := hx
  have hxne := CuspidalSupport.nontrivial_of_isIrreducible x.obj.representation
  have hιs : Function.Surjective (SmoothRep.hom ι) := by
    refine (Representation.IsIrreducible.surjective_or_eq_zero (SmoothRep.hom ι)).resolve_right ?_
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : x.obj)
    apply hv
    apply hι
    rw [h0]
    rfl
  have eι := SmoothRep.mkIso (Representation.IntertwiningMap.ofBijective (SmoothRep.hom ι) ⟨hι, hιs⟩)
  -- lengths of uniform Jacquet modules
  have hlen2 := kpUniformPair_jacquet_length H hn hA c hc ψ D ε hd (lam' 0) (lam' 1) (hlamq' 0)
    (hlamq' 1) ωx _ hprod
  have hJw := kpNormalizedJacquetShapeIso ((𝒢) (2 * d)) (D (2 * d)) hn ε
    (BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.uniform 2 d hd))
    (kpRootShape_leviRootSubsetEquiv _ _) x
  have hirr : ((kpLeviJacquet ((𝒢) (2 * d)) (D (2 * d)) hn (Finset.subset_univ
      (BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.uniform 2 d hd)))).obj
      (SmoothRep.pullback (kpWholeLeviEquiv ((𝒢) (2 * d)) (D (2 * d))) x.obj)).IsIrreducible :=
    SmoothRep.isIrreducible_of_iso hJw ((isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hJxirr)
  have hirr' : ((kpLeviJacquet ((𝒢) (2 * d)) (D (2 * d)) hn (Finset.subset_univ
      (BlockShape.leviRootSubsetEquiv (2 * d) (BlockShape.uniform 2 d hd)))).obj
      (SmoothRep.pullback (kpWholeLeviEquiv ((𝒢) (2 * d)) (D (2 * d)))
        ((kpNormalizedInduction ((𝒢) (2 * d)) (D (2 * d)) hn ε
          (BlockShape.uniform 2 d hd)).obj ((kpNormalizedJacquet ((𝒢) (2 * d)) (D (2 * d)) hn ε
            (BlockShape.uniform 2 d hd)).obj x)).obj)).IsIrreducible :=
    SmoothRep.isIrreducible_of_iso ((kpLeviJacquet ((𝒢) (2 * d)) (D (2 * d)) hn
      (Finset.subset_univ _)).mapIso ((SmoothRep.pullbackFunctor (kpWholeLeviEquiv ((𝒢) (2 * d))
        (D (2 * d)))).mapIso eι)) hirr
  have h12 := (repLength_eq_one_iff.mpr hirr').symm.trans hlen2
  exact absurd h12 (by decide)

set_option maxHeartbeats 16000000 in
open Classical in
include hζ hH hψ in
/-- **Irreducibility of `x × y` with words `b c b'` and `b b' c`.** Let `x` and `y` be
irreducible genuine representations of ranks `2 d` and `d` whose uniform Jacquet modules are the
metaplectic tensor products of the irreducible quasicuspidal letters `lam 0, lam 1` and `lam 2`.
Assume that the lifted `n`-th power of `a` acts on the letters by scalars `zl i` with
`zl 2 = zl 0 ≠ zl 1`, that every product of two letters among `lam 0, lam 2` is irreducible, and
that no irreducible subrepresentation of a product `P` of `(x, y)` has a uniform Jacquet module
isomorphic to a metaplectic tensor product of `lam 0, lam 1, lam 2`. Then `P` is irreducible. -/
theorem kpSingletonFirst_isIrreducible
    (lam : Fin (2 + 1) → KPFamilyRep (KK) H c ε D d)
    (hlam : ∀ i, letI := (D d).topology; (lam i).obj.IsIrreducible)
    (hlamq : ∀ i, letI := (D d).topology;
      IsKPQuasicuspidal ((𝒢) d) (D d) hn (lam i).obj.representation)
    (a : Fˣ) (zl : Fin (2 + 1) → ℂ)
    (hzl : ∀ i, letI := (D d).topology; ∀ v : (lam i).obj,
      (lam i).obj.representation (coverScalarPower ((𝒢) d) n a) v = zl i • v)
    (hz2 : zl 2 = zl 0) (hz1 : zl 1 ≠ zl 0)
    (x : KPFamilyRep (KK) H c ε D (2 * d)) (y : KPFamilyRep (KK) H c ε D (1 * d))
    (hx : letI := (D (2 * d)).topology; x.obj.IsIrreducible)
    (hy : letI := (D (1 * d)).topology; y.obj.IsIrreducible)
    (mx : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform 2 d hd)
      (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c) ((𝒢) (2 * d))
      (MonoidHom.id _) ((BlockShape.uniform 2 d hd).leviEmbedding F))
    (ωx : Subgroup.center ((𝒢) (2 * d)).Extension →* ℂˣ)
    (hJx : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n ((𝒢) (2 * d)) hn
      (D (2 * d)) ε (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c mx hA
      (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.two_pos
      (fun j => lam ⟨j, by have := j.isLt; change (j : ℕ) < 2 at this; omega⟩) ωx
      ((kpNormalizedJacquet ((𝒢) (2 * d)) (D (2 * d)) hn ε (BlockShape.uniform 2 d hd)).obj x))
    (my : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform 1 d hd)
      (fun i => (KK) ((BlockShape.uniform 1 d hd).size i)) H c) ((𝒢) (1 * d))
      (MonoidHom.id _) ((BlockShape.uniform 1 d hd).leviEmbedding F))
    (ωy : Subgroup.center ((𝒢) (1 * d)).Extension →* ℂˣ)
    (hJy : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 1 d hd) n ((𝒢) (1 * d)) hn
      (D (1 * d)) ε (fun i => (KK) ((BlockShape.uniform 1 d hd).size i)) H c my hA
      (fun i => D ((BlockShape.uniform 1 d hd).size i)) Nat.one_pos
      (fun j => lam ⟨2 + j, by have := j.isLt; change (j : ℕ) < 1 at this; omega⟩) ωy
      ((kpNormalizedJacquet ((𝒢) (1 * d)) (D (1 * d)) hn ε (BlockShape.uniform 1 d hd)).obj y))
    (mU : KPShapeComparison (K := KK) (H := H) (c := c) (BU3))
    (hsq : ∀ u v : Fin (2 + 1), u ≠ 1 → v ≠ 1 →
      ∀ (ω' : Subgroup.center ((𝒢) (2 * d)).Extension →* ℂˣ)
        (P' : KPFamilyRep (KK) H c ε D (2 * d)),
      IsKPInducedProduct hn hA (KK) H c D ε (BlockShape.uniform 2 d hd) Nat.zero_lt_two
        (fun j => ![lam u, lam v] j) ω' P' → letI := (D (2 * d)).topology; P'.obj.IsIrreducible)
    (ω : Subgroup.center ((𝒢) ((2 + 1) * d)).Extension →* ℂˣ)
    (P : KPFamilyRep (KK) H c ε D ((2 + 1) * d))
    (hP : IsKPInducedProduct hn hA (KK) H c D ε (BP3) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos Nat.two_pos hd) (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 2 1 d) x y)
      ω P)
    (hB : ∀ T : KPFamilyRep (KK) H c ε D ((2 + 1) * d),
      (letI := (D ((2 + 1) * d)).topology; T.obj.IsIrreducible) →
      (letI := (D ((2 + 1) * d)).topology; T.obj.IsSubrepresentation P.obj) →
      ∀ (ωT : Subgroup.center ((𝒢) ((2 + 1) * d)).Extension →* ℂˣ)
        (XT : KPGenuineLeviSmoothRep.{u, u} ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)).topology ε
          (BU3)),
      IsGenuineMetaplecticTensorProduct (BU3) n ((𝒢) ((2 + 1) * d)) hn (D ((2 + 1) * d)) ε
        (fun i => (KK) ((BU3).size i)) H c mU hA (fun i => D ((BU3).size i))
        (show 0 < 2 + 1 by omega) (fun i => lam i) ωT XT →
      Nonempty ((kpNormalizedJacquet ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn ε (BU3)).obj T ≅
        XT) → False) :
    letI := (D ((2 + 1) * d)).topology; P.obj.IsIrreducible := by
  let : TopologicalSpace ((𝒢) ((2 + 1) * d)).Extension := (D ((2 + 1) * d)).topology
  let : IsTopologicalGroup ((𝒢) ((2 + 1) * d)).Extension := (D ((2 + 1) * d)).isTopologicalGroup
  obtain ⟨A0, hA0, hc0, -, hsubP, hlenP, hfin, W, hW, hWsc, hWt, hcount, hPCL⟩ :=
    kpPairProduct_words hζ H hH hn hA c hc ψ hψ D ε Nat.two_pos Nat.one_pos hd
      kpMetaplecticTensorJacquetLength lam hlamq x y hx hy mx ωx hJx my ωy hJy mU a zl hzl ω P hP
  -- the shuffles of `(2, 1)`
  have hshape : ∀ e : Equiv.Perm (Fin (2 + 1)), e.symm 0 < e.symm 1 →
      (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 2) ∨ (e 0 = 0 ∧ e 1 = 2 ∧ e 2 = 1) ∨
        (e 0 = 2 ∧ e 1 = 0 ∧ e 2 = 1) := by decide
  have hsh : ∀ e : Equiv.Perm (Fin (2 + 1)), IsKPUniformBlockShuffle hd
      (BlockShape.leviRootSubsetEquiv ((2 + 1) * d) (BP3)) e.symm → e.symm 0 < e.symm 1 :=
    fun e h => IsKPUniformBlockShuffle.pair_lt Nat.two_pos Nat.one_pos hd h (i := 0) (j := 1)
      (by decide) (Or.inl (by decide))
  have hWQ : ∀ e (μ : Fin (2 + 1) → ℂ), kpScalarWordClass (D := D) hd mU a μ
      (SmoothRep.irreducibleIsoClass (W e) (hW e)) ↔ ∀ i, zl (e i) = μ i := by
    intro e μ
    have : (W e).representation.IsIrreducible := hW e
    have hne := CuspidalSupport.nontrivial_of_isIrreducible (W e).representation
    constructor
    · intro hQ i
      exact HasKPScalarAt.eq_of_nontrivial hd mU a (hWsc e i) (hQ i)
    · intro h i
      rw [← h i]
      exact hWsc e i
  -- bounds on the word counts of the uniform Jacquet module of `P`
  have hP1 : SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU a zl) ⟨_, hfin⟩ ≤ 1 := by
    refine (hcount _).trans ?_
    have hsub : Finset.univ.filter (fun e : Equiv.Perm (Fin (2 + 1)) =>
        IsKPUniformBlockShuffle hd (BlockShape.leviRootSubsetEquiv ((2 + 1) * d) (BP3)) e.symm ∧
          (kpScalarWordClass (D := D) hd mU a zl) (SmoothRep.irreducibleIsoClass (W e) (hW e))) ⊆ {1} := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨hs, hq⟩ := he
      have hz := (hWQ e zl).mp hq
      rw [Finset.mem_singleton]
      rcases hshape e (hsh e hs) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact Equiv.ext fun i => by fin_cases i <;> simp_all
      · exfalso
        have := hz 1
        rw [h1, hz2] at this
        exact hz1 this.symm
      · exfalso
        have := hz 1
        rw [h1] at this
        exact hz1 this.symm
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hP2 : SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) ⟨_, hfin⟩ ≤ 2 := by
    refine (hcount _).trans ?_
    have hsub : Finset.univ.filter (fun e : Equiv.Perm (Fin (2 + 1)) =>
        IsKPUniformBlockShuffle hd (BlockShape.leviRootSubsetEquiv ((2 + 1) * d) (BP3)) e.symm ∧
          (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) (SmoothRep.irreducibleIsoClass (W e) (hW e))) ⊆
        Finset.univ.filter (fun e : Equiv.Perm (Fin (2 + 1)) => e 2 = 1) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨hs, hq⟩ := he
      have hz := (hWQ e _).mp hq
      rcases hshape e (hsh e hs) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exfalso
        have := hz 2
        rw [h2, hz2] at this
        exact hz1 this.symm
      · exact h2
      · exact h2
    have hcard : (Finset.univ.filter (fun e : Equiv.Perm (Fin (2 + 1)) => e 2 = 1)).card = 2 := by
      decide
    exact_mod_cast (Finset.card_le_card hsub).trans hcard.le
  have hP3 : SmoothRep.ClassCount.count (fun z => ¬ (kpScalarWordClass (D := D) hd mU a zl) z ∧
      ¬ (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) z) ⟨_, hfin⟩ ≤ 0 := by
    refine (hcount _).trans (le_of_eq ?_)
    norm_cast
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨hs, hn1, hn2⟩ := he
    rcases hshape e (hsh e hs) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact hn1 ((hWQ e zl).mpr fun i => by fin_cases i <;> simp [h0, h1, h2])
    · exact hn2 ((hWQ e _).mpr fun i => by fin_cases i <;> simp [h0, h1, h2, hz2])
    · exact hn2 ((hWQ e _).mpr fun i => by fin_cases i <;> simp [h0, h1, h2, hz2])
  -- the shuffles carrying the two words
  have hone : ∀ e : Equiv.Perm (Fin (2 + 1)), IsKPUniformBlockShuffle hd
      (BlockShape.leviRootSubsetEquiv ((2 + 1) * d) (BP3)) e.symm →
      (kpScalarWordClass (D := D) hd mU a zl) (SmoothRep.irreducibleIsoClass (W e) (hW e)) → e = 1 := by
    intro e hs hq
    have hz := (hWQ e zl).mp hq
    rcases hshape e (hsh e hs) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact Equiv.ext fun i => by fin_cases i <;> simp_all
    · exfalso
      have := hz 1
      rw [h1, hz2] at this
      exact hz1 this.symm
    · exfalso
      have := hz 1
      rw [h1] at this
      exact hz1 this.symm
  have htwo : ∀ e : Equiv.Perm (Fin (2 + 1)), IsKPUniformBlockShuffle hd
      (BlockShape.leviRootSubsetEquiv ((2 + 1) * d) (BP3)) e.symm →
      (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) (SmoothRep.irreducibleIsoClass (W e) (hW e)) → e 2 = 1 := by
    intro e hs hq
    have hz := (hWQ e _).mp hq
    rcases hshape e (hsh e hs) with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exfalso
      have := hz 2
      rw [h2, hz2] at this
      exact hz1 this.symm
    · exact h2
    · exact h2
  have htot : ∀ X : SmoothRep.FiniteLengthObject.{0, u, u} ℂ
      (kpStandardLevi ((𝒢) ((2 + 1) * d)) (IU3)),
      SmoothRep.ClassCount.count (fun _ => True) X ≤ SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU a zl) X +
        SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) X + SmoothRep.ClassCount.count (fun z => ¬ (kpScalarWordClass (D := D) hd mU a zl) z ∧ ¬ (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) z) X := by
    intro X
    rw [SmoothRep.ClassCount.count_split (fun _ => True) (kpScalarWordClass (D := D) hd mU a zl) X,
      SmoothRep.ClassCount.count_split (fun z => True ∧ ¬ (kpScalarWordClass (D := D) hd mU a zl) z) (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) X]
    have a1 := SmoothRep.ClassCount.count_mono (Q := fun z => True ∧ (kpScalarWordClass (D := D) hd mU a zl) z) (R := (kpScalarWordClass (D := D) hd mU a zl))
      (fun _ h => h.2) X
    have a2 := SmoothRep.ClassCount.count_mono (Q := fun z => (True ∧ ¬ (kpScalarWordClass (D := D) hd mU a zl) z) ∧ (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) z) (R := (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]))
      (fun _ h => h.2) X
    have a3 := SmoothRep.ClassCount.count_mono (Q := fun z => (True ∧ ¬ (kpScalarWordClass (D := D) hd mU a zl) z) ∧ ¬ (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) z) (R := (fun z => ¬ (kpScalarWordClass (D := D) hd mU a zl) z ∧ ¬ (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) z))
      (fun _ h => ⟨h.1.2, h.2⟩) X
    omega
  have hsize : ∀ i, (kpRootShape ((2 + 1) * d) (IU3)).size i = d := by
    have h : ∀ (C : BlockShape ((2 + 1) * d)), C = BU3 → ∀ i : Fin C.length, C.size i = d := by
      intro C h
      subst h
      intro i
      rfl
    exact h _ (kpRootShape_leviRootSubsetEquiv _ _)
  -- an irreducible subrepresentation `T` of `P`
  have hPfin : P.obj.HasFiniteLength := hP.hasFiniteLength
  have hPne : Nontrivial P.obj := by
    by_contra hn0
    have : Subsingleton P.obj := not_nontrivial_iff_subsingleton.mp hn0
    have : Subsingleton (SmoothRep.pullback (kW3) P.obj) := (inferInstance : Subsingleton P.obj)
    have hz := ExactFunctorIrreducibility.obj_subsingleton (JU3)
      (kpLeviJacquet_isExact ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn _)
      (SmoothRep.pullback (kW3) P.obj)
    have h0 := (repLength_eq_zero_iff
      (ρ := ((JU3).obj (SmoothRep.pullback (kW3) P.obj)).representation)).mpr hz
    rw [hlenP] at h0
    exact absurd h0 (by norm_num)
  obtain ⟨T0, hT0, j, hj⟩ := Classification.SegmentHeadSupport.exists_irreducible_subrepresentation hPfin
  let T : KPFamilyRep (KK) H c ε D ((2 + 1) * d) :=
    ⟨T0, GenuineSmoothRep.property_of_injective _ ε j hj P.property⟩
  obtain ⟨hfinT, hT1⟩ := hPCL T hT0 j hj
  obtain ⟨jT, hjT⟩ : ∃ jT : (JU3).obj (SmoothRep.pullback (kW3) T.obj) ⟶
      (JU3).obj (SmoothRep.pullback (kW3) P.obj), Function.Injective (SmoothRep.hom jT) :=
    ⟨(JU3).map ((SmoothRep.pullbackFunctor (kW3)).map j), ExactSmoothTransport.map_injective _
      (kpLeviJacquet_isExact ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn _) _ hj⟩
  have hTP : ∀ Q, SmoothRep.ClassCount.count Q ⟨_, hfinT⟩ ≤ SmoothRep.ClassCount.count Q ⟨_, hfin⟩ :=
    fun Q => SmoothRep.ClassCount.count_le_of_injective Q ⟨_, hfinT⟩ ⟨_, hfin⟩ (SmoothRep.hom jT) hjT
  by_cases hQ2T : 1 ≤ SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) ⟨_, hfinT⟩
  · by_cases hsurj : Function.Surjective (SmoothRep.hom j)
    · exact SmoothRep.isIrreducible_of_iso
        (SmoothRep.mkIso (Representation.IntertwiningMap.ofBijective (SmoothRep.hom j) ⟨hj, hsurj⟩))
        hT0
    exfalso
    -- the quotient of `P` by `T`
    have hE := Derivative.LevelCalculus.isShortExact_mkQ j hj
    have hE' := Derivative.LevelCalculus.isShortExact_map
      (kpLeviJacquet_isExact ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn
        (Finset.subset_univ (IU3)))
      (show Derivative.LevelCalculus.IsShortExact ((SmoothRep.pullbackFunctor (kW3)).map j)
        ((SmoothRep.pullbackFunctor (kW3)).map (SmoothRep.mkQ P.obj (SmoothRep.hom j).range)) from
        ⟨hE.injective, hE.surjective, hE.exact⟩)
    have hfinq : ((JU3).obj (SmoothRep.pullback (kW3)
        (SmoothRep.quotient P.obj (SmoothRep.hom j).range))).HasFiniteLength :=
      IsFiniteLength.of_surjective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (SmoothRep.hom ((JU3).map ((SmoothRep.pullbackFunctor (kW3)).map
          (SmoothRep.mkQ P.obj (SmoothRep.hom j).range))))) hfin hE'.surjective
    have hsplit : ∀ Q, SmoothRep.ClassCount.count Q ⟨_, hfin⟩ =
        SmoothRep.ClassCount.count Q ⟨_, hfinT⟩ + SmoothRep.ClassCount.count Q ⟨_, hfinq⟩ :=
      fun Q => SmoothRep.ClassCount.count_shortExact Q ⟨_, hfinT⟩ ⟨_, hfin⟩ ⟨_, hfinq⟩ _ _
        ⟨hE'.injective, hE'.surjective, hE'.exact⟩
    -- an irreducible quotient `C` of `P` that is a subquotient of `P / T`
    have hq0 : SmoothRep.hom (SmoothRep.mkQ P.obj (SmoothRep.hom j).range) ≠ 0 := by
      intro h0
      apply hsurj
      intro v
      have hv : v ∈ LinearMap.ker (SmoothRep.hom (SmoothRep.mkQ P.obj
          (SmoothRep.hom j).range)).toLinearMap := by
        show (SmoothRep.hom (SmoothRep.mkQ P.obj (SmoothRep.hom j).range)) v = 0
        rw [h0]
        rfl
      rw [← hE.exact] at hv
      exact LinearMap.mem_range.mp hv
    obtain ⟨C0, hC0, ⟨qC, hqC⟩, hC0s⟩ :=
      SmoothRep.exists_irreducible_quotient_subquotient_of_nonzero hPfin _ hq0
    have hC0P : C0.IsSubquotient P.obj :=
      SmoothRep.isSubquotient_iff_exists.mpr ⟨P.obj, 𝟙 _, qC, fun _ _ h => h, hqC⟩
    let C : KPFamilyRep (KK) H c ε D ((2 + 1) * d) :=
      ⟨C0, GenuineSmoothRep.property_of_subquotient _ ε hC0P P.property⟩
    have hsqC := ExactSmoothTransport.map_isSubquotient (JU3)
      (kpLeviJacquet_isExact ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn _)
      (CuspidalSupportReduction.isSubquotient_pullback (kW3) hC0s)
    have hfinC : ((JU3).obj (SmoothRep.pullback (kW3) C.obj)).HasFiniteLength :=
      Aubert.General.RepresentedParabolic.hasFiniteLength_of_isSubquotient hfinq hsqC
    have hCq : ∀ Q, SmoothRep.ClassCount.count Q ⟨_, hfinC⟩ ≤
        SmoothRep.ClassCount.count Q ⟨_, hfinq⟩ :=
      fun Q => SmoothRep.ClassCount.count_le_of_isSubquotient Q ⟨_, hfinq⟩ ⟨_, hfinC⟩ hsqC
    have hsqCP := ExactSmoothTransport.map_isSubquotient (JU3)
      (kpLeviJacquet_isExact ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn _)
      (CuspidalSupportReduction.isSubquotient_pullback (kW3) hC0P)
    -- the counts of `C`
    have k1 := hsplit (kpScalarWordClass (D := D) hd mU a zl)
    have k2 := hsplit (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1])
    have k3 := hsplit (fun z => ¬ (kpScalarWordClass (D := D) hd mU a zl) z ∧ ¬ (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) z)
    have n1 := SmoothRep.ClassCount.count_nonneg (kpScalarWordClass (D := D) hd mU a zl) ⟨_, hfinq⟩
    have n2 := SmoothRep.ClassCount.count_nonneg (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) ⟨_, hfinq⟩
    have n3 := SmoothRep.ClassCount.count_nonneg (fun z => ¬ (kpScalarWordClass (D := D) hd mU a zl) z ∧ ¬ (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) z) ⟨_, hfinT⟩
    have m1 := hCq (kpScalarWordClass (D := D) hd mU a zl)
    have m2 := hCq (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1])
    have m3 := hCq (fun z => ¬ (kpScalarWordClass (D := D) hd mU a zl) z ∧ ¬ (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) z)
    have ht := htot ⟨_, hfinC⟩
    -- `C` has a nonzero uniform Jacquet module
    have hCIS : KPCuspidalInductionSubquotient ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn
        (Finset.subset_univ (IU3)) (SmoothRep.pullback (kW3) P.obj) := by
      obtain ⟨g, hg⟩ := hsubP
      exact ⟨A0, hc0, SmoothRep.isSubquotient_iff_exists.mpr ⟨_, g, 𝟙 _, hg, fun v => ⟨v, rfl⟩⟩⟩
    have hC0ne : Nontrivial (SmoothRep.pullback (kW3) C.obj) :=
      CuspidalSupport.QuasicuspidalEmbedding.nontrivial_of_isIrreducible C0.representation hC0
    have hntC := KPCuspidalInductionSubquotient.uniformJacquet_nontrivial ((𝒢) ((2 + 1) * d))
      (D ((2 + 1) * d)) hn hd hsize hCIS _
      (CuspidalSupportReduction.isSubquotient_pullback (kW3) hC0P) hC0ne
    have hirrC : ((JU3).obj (SmoothRep.pullback (kW3) C.obj)).IsIrreducible :=
      @SmoothRep.ClassCount.isIrreducible_of_count_le_one _ _ _ ⟨_, hfinC⟩ hntC (by omega)
    have hcl : ∀ Q, SmoothRep.ClassCount.count Q ⟨_, hfinC⟩ =
        if Q (SmoothRep.irreducibleIsoClass _ hirrC) then 1 else 0 :=
      fun Q => SmoothRep.ClassCount.count_irreducible Q _ hirrC
    have hQ2C : (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) (SmoothRep.irreducibleIsoClass _ hirrC) := by
      by_contra hn2
      have hn1 : ¬ (kpScalarWordClass (D := D) hd mU a zl) (SmoothRep.irreducibleIsoClass _ hirrC) := by
        intro hq
        have := hcl (kpScalarWordClass (D := D) hd mU a zl)
        rw [ite_eq_left hq] at this
        omega
      have := hcl (fun z => ¬ (kpScalarWordClass (D := D) hd mU a zl) z ∧ ¬ (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) z)
      rw [ite_eq_left ⟨hn1, hn2⟩] at this
      omega
    -- the uniform Jacquet module of `C` is a word `W e` with `e 2 = 1`
    have hcC : 1 ≤ SmoothRep.ClassCount.count (fun z => z = SmoothRep.irreducibleIsoClass _ hirrC)
        ⟨_, hfin⟩ := by
      have h' : SmoothRep.ClassCount.count (fun z => z = SmoothRep.irreducibleIsoClass _ hirrC)
          ⟨_, hfinC⟩ = 1 := by
        rw [hcl]
        exact ite_eq_left rfl
      exact h'.symm.le.trans (SmoothRep.ClassCount.count_le_of_isSubquotient _ ⟨_, hfin⟩
        ⟨_, hfinC⟩ hsqCP)
    have hcard := hcC.trans (hcount _)
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by exact_mod_cast hcard)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨hes, hecl⟩ := he
    have he2 := htwo e hes (hecl ▸ hQ2C)
    have he0 : e 0 ≠ 1 := fun h => absurd (e.injective (h.trans he2.symm)) (by decide)
    have he1 : e 1 ≠ 1 := fun h => absurd (e.injective (h.trans he2.symm)) (by decide)
    obtain ⟨eW⟩ := (SmoothRep.irreducibleIsoClass_eq_iff _ _).mp hecl
    obtain ⟨Xe, hXe, ⟨ie⟩⟩ := hWt e
    obtain ⟨eC⟩ := nonempty_iso_of_pullback (kpShapeLeviEquiv ((𝒢) ((2 + 1) * d))
      (D ((2 + 1) * d)) (IU3) (kpRootShape_leviRootSubsetEquiv _ _))
      (kpNormalizedJacquetShapeIso ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn ε (IU3)
        (kpRootShape_leviRootSubsetEquiv _ _) C ≪≫ eW.symm ≪≫ ie)
    have hJC := IsGenuineMetaplecticTensorProduct.of_iso
      (i := (ObjectProperty.isoMk _ eC).symm) (h := hXe)
    exact kp_false_of_single_word_irreducible_pair hζ H hH hn hA c hc ψ hψ D ε hd C hC0
      (fun i => lam (e i)) (fun i => hlam _) (fun i => hlamq _) mU ω hJC
      (hsq (e 0) (e 1) he0 he1)
  · exfalso
    -- the uniform Jacquet module of `T` is irreducible with the word `zl`
    have c1 := (hTP (kpScalarWordClass (D := D) hd mU a zl)).trans hP1
    have c3 := (hTP (fun z => ¬ (kpScalarWordClass (D := D) hd mU a zl) z ∧ ¬ (kpScalarWordClass (D := D) hd mU a ![zl 0, zl 0, zl 1]) z)).trans hP3
    have ht := htot ⟨_, hfinT⟩
    have hntT := SmoothRep.ClassCount.nontrivial_of_one_le_count _ ⟨_, hfinT⟩ hT1
    have hirrT : ((JU3).obj (SmoothRep.pullback (kW3) T.obj)).IsIrreducible :=
      SmoothRep.ClassCount.isIrreducible_of_count_le_one ⟨_, hfinT⟩ (by omega)
    have hQ1T : (kpScalarWordClass (D := D) hd mU a zl) (SmoothRep.irreducibleIsoClass _ hirrT) := by
      have h := SmoothRep.ClassCount.count_irreducible (kpScalarWordClass (D := D) hd mU a zl) _ hirrT
      have h' : SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU a zl) ⟨_, hfinT⟩ =
          if (kpScalarWordClass (D := D) hd mU a zl) (SmoothRep.irreducibleIsoClass _ hirrT) then 1 else 0 := h
      split_ifs at h' with hq
      · exact hq
      · omega
    -- it is the word of the identity
    have hcT : 1 ≤ SmoothRep.ClassCount.count (fun z => z = SmoothRep.irreducibleIsoClass _ hirrT)
        ⟨_, hfin⟩ := by
      have h := SmoothRep.ClassCount.count_irreducible
        (fun z => z = SmoothRep.irreducibleIsoClass _ hirrT) _ hirrT
      have h' : SmoothRep.ClassCount.count (fun z => z = SmoothRep.irreducibleIsoClass _ hirrT)
          ⟨_, hfinT⟩ = 1 := by
        rw [show SmoothRep.ClassCount.count (fun z => z = SmoothRep.irreducibleIsoClass _ hirrT)
          ⟨_, hfinT⟩ = _ from h]
        exact ite_eq_left rfl
      exact h'.symm.le.trans (hTP _)
    have hcard := hcT.trans (hcount _)
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by exact_mod_cast hcard)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨hes, hecl⟩ := he
    have he1 := hone e hes (hecl ▸ hQ1T)
    subst he1
    obtain ⟨eW⟩ := (SmoothRep.irreducibleIsoClass_eq_iff _ _).mp hecl
    obtain ⟨X1, hX1, ⟨i1⟩⟩ := hWt 1
    have hiso := nonempty_iso_of_pullback (kpShapeLeviEquiv ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d))
      (IU3) (kpRootShape_leviRootSubsetEquiv _ _))
      (kpNormalizedJacquetShapeIso ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn ε (IU3)
        (kpRootShape_leviRootSubsetEquiv _ _) T ≪≫ eW.symm ≪≫ i1)
    obtain ⟨eT⟩ := hiso
    exact hB T hT0 ⟨j, hj⟩ ω X1 hX1 ⟨ObjectProperty.isoMk _ eT⟩

end KPFamily

end Langlands.KazhdanPatterson
