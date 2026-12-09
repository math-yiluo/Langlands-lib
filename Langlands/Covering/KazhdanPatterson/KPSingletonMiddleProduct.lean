import Langlands.Covering.KazhdanPatterson.KPSingletonMiddleWordDown
import Langlands.Covering.KazhdanPatterson.KPSingletonFirstLine
import Langlands.Covering.KazhdanPatterson.KPSingletonFrobeniusCount

/-! # The product `Z(ρν^x, ρν^{x+s₀}, ρν^{x+2s₀}) × ρν^{x+s₀}` on a cuspidal line is irreducible -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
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
local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)
local notation "LT" => kpLineTwist H hn hA c hc ψ ε D
local notation "RC" => rankCastRep (KK) H c ε D (Nat.one_mul _).symm

variable {d : ℕ} (hd : 0 < d)

local notation "kW4" => kpWholeLeviEquiv ((𝒢) ((3 + 1) * d)) (D ((3 + 1) * d))
local notation "JU4" => kpLeviJacquet ((𝒢) ((3 + 1) * d)) (D ((3 + 1) * d)) hn
  (Finset.subset_univ (BlockShape.leviRootSubsetEquiv ((3 + 1) * d)
    (BlockShape.uniform (3 + 1) d hd)))

set_option hygiene false in
local notation "lamQ" => fun i : Fin (1 + 2 + 1) =>
  kpLineTwist H hn hA c hc ψ ε D (![x₀, x₀ + s₀, x₀ + s₀ + s₀, x₀ + s₀] i) ρ
set_option hygiene false in
local notation "zlQ" => fun i : Fin (1 + 2 + 1) =>
  zf (![x₀, x₀ + s₀, x₀ + s₀ + s₀, x₀ + s₀] i)
set_option hygiene false in
local notation "zlB" => fun i : Fin (3 + 1) =>
  zf (![x₀, x₀ + s₀, x₀ + s₀, x₀ + s₀ + s₀] i)
set_option hygiene false in
local notation "lamP" => fun i : Fin (3 + 1) =>
  kpLineTwist H hn hA c hc ψ ε D (![x₀, x₀ + s₀, x₀ + s₀ + s₀, x₀ + s₀] i) ρ
set_option hygiene false in
local notation "zlP" => fun i : Fin (3 + 1) =>
  zf (![x₀, x₀ + s₀, x₀ + s₀ + s₀, x₀ + s₀] i)
set_option hygiene false in
local notation "zlC" => fun i : Fin (3 + 1) =>
  zf (![x₀ + s₀, x₀, x₀ + s₀, x₀ + s₀ + s₀] i)
local notation "MU4" => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
  (Nat.mul_pos (show 0 < 3 + 1 by omega) hd) (BlockShape.uniform (3 + 1) d hd)
set_option hygiene false in
local notation "QW" => kpScalarWordClass (D := D) hd (MU4) (ϖ)

set_option maxHeartbeats 16000000 in
include hζ hH hψ in
/-- **No irreducible representation with the single word `ρν^{x+s₀}, ρν^x, ρν^{x+s₀}`.** Let `ρ`
be irreducible quasicuspidal of rank `d` with reducibility exponent `s₀`. No irreducible genuine
representation of rank `3 d` has a uniform Jacquet module that is a metaplectic tensor product of
`(ρ ν ^ (x + s₀), ρ ν ^ x, ρ ν ^ (x + s₀))`: a real twist centers the line and
`kpLine_false_of_middle_word_down` applies. -/
theorem kpLine_false_of_word_down (ρ : KPFamilyRep (KK) H c ε D d)
    (hirr : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D d).topology; IsKPQuasicuspidal ((𝒢) d) (D d) hn ρ.obj.representation)
    {s₀ : ℝ} (hexp : IsKPReducibilityExponent hn hA (KK) H c D ε hd ρ s₀) (x : ℝ)
    (T : KPFamilyRep (KK) H c ε D (3 * d))
    (hT : letI := (D (3 * d)).topology; T.obj.IsIrreducible)
    (mT : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform 3 d hd))
    (ωT : Subgroup.center ((𝒢) (3 * d)).Extension →* ℂˣ)
    (hJT : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 3 d hd) n ((𝒢) (3 * d)) hn
      (D (3 * d)) ε (fun i => (KK) ((BlockShape.uniform 3 d hd).size i)) H c mT hA
      (fun i => D ((BlockShape.uniform 3 d hd).size i)) (by norm_num)
      (fun j => LT (![x + s₀, x, x + s₀] j) ρ) ωT
      ((kpNormalizedJacquet ((𝒢) (3 * d)) (D (3 * d)) hn ε (BlockShape.uniform 3 d hd)).obj T)) :
    False := by
  let : TopologicalSpace ((𝒢) d).Extension := (D d).topology
  let : TopologicalSpace ((𝒢) (3 * d)).Extension := (D (3 * d)).topology
  obtain ⟨s, χ₀, hχ₀, hnorm₀, hu⟩ := exists_unitarizable_kpLineTwist H hn hA c hc ψ D ε hd ρ
    hirr hq
  have hred := hasReducibleTensorInduction_of_isKPReducibilityExponent hζ H hH hn hA c hc ψ hψ D
    ε hd ρ hirr hexp
  obtain ⟨ω', hJT'⟩ := kpLineTwist_jacquet_tensor H hn hA c hc ψ D ε hd (k := 3) (by norm_num) T
    (fun i : Fin 3 => LT (![x + s₀, x, x + s₀] i) ρ) mT ωT _ hJT (Iso.refl _) (s - (x + s₀))
  have hJT'' : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 3 d hd) n ((𝒢) (3 * d)) hn
      (D (3 * d)) ε (fun i => (KK) ((BlockShape.uniform 3 d hd).size i)) H c mT hA
      (fun i => D ((BlockShape.uniform 3 d hd).size i)) (by norm_num)
      (fun i => LT (s - (x + s₀) + ![x + s₀, x, x + s₀] i) ρ) ω'
      ((kpNormalizedJacquet ((𝒢) (3 * d)) (D (3 * d)) hn ε (BlockShape.uniform 3 d hd)).obj
        (LT (s - (x + s₀)) T)) := by
    refine IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences _ n _ hn
      (D (3 * d)) ε _ H c _ hA _ (by norm_num) ?_ hJT'
    intro i
    let := (D d).topology
    have h := isKPWeaklyEquivalent_of_iso (inl ((𝒢) d)) (projection ((𝒢) d))
      (D d).continuous_projection (projection_inl ((𝒢) d)) n hn ε
      (kpRealPowerTwistAddIso (inl ((𝒢) d)) (projection ((𝒢) d)) (D d).continuous_projection
        (projection_inl ((𝒢) d)) ε (s - (x + s₀)) (![x + s₀, x, x + s₀] i) ρ)
    exact h
  have hT' : (LT (s - (x + s₀)) T).obj.IsIrreducible :=
    (kpRealPowerTwist_isIrreducible_iff (inl ((𝒢) (3 * d))) (projection ((𝒢) (3 * d)))
      (D (3 * d)).continuous_projection (projection_inl ((𝒢) (3 * d))) ε _ T).mpr hT
  exact kpLine_false_of_middle_word_down hζ H hH hn hA c hc ψ hψ D ε hd ρ hirr hq s χ₀ hχ₀
    hnorm₀ hu hexp.1 hred (fun i : Fin (2 + 1) => s - (x + s₀) + ![x + s₀, x, x + s₀] i)
    (by show s - (x + s₀) + (x + s₀) = s; ring) (by show s - (x + s₀) + x = s - s₀; ring)
    (by show s - (x + s₀) + (x + s₀) = s; ring) (LT (s - (x + s₀)) T) hT' mT ω' hJT''

set_option maxHeartbeats 8000000 in
open Classical in
include hζ hH hψ in
/-- **Irreducible subrepresentations of `Z(a b c) × b` carry `a b b c` twice** (Lapid and Mínguez,
proof of Lemma A.7, the case `[-1, 1] × [0]`). Let `Z₁` be irreducible of rank `3 d` with uniform
Jacquet word `a b c` (`a = ρν^x`, `b = ρν^{x+s₀}`, `c = ρν^{x+2s₀}`), and let `T` be an irreducible
subrepresentation of a product `P` of `Z₁` and `b`. Then `Z₁` embeds in a product `a × y` with `y`
of word `b c`; `P` lies in a product `Q` of `(a, y, b)`, isomorphic to a product of `a` and the
irreducible `W = y × b`; Frobenius reciprocity gives the word `a b b c` twice in the uniform Jacquet
module of `T`. -/
theorem kpLine_middle_sub_count (ρ : KPFamilyRep (KK) H c ε D d)
    (hirr : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D d).topology; IsKPQuasicuspidal ((𝒢) d) (D d) hn ρ.obj.representation)
    {s₀ : ℝ} (hexp : IsKPReducibilityExponent hn hA (KK) H c D ε hd ρ s₀) (x₀ : ℝ)
    (zf : ℝ → ℂ) (hzinj : Function.Injective zf)
    (hzf : ∀ x : ℝ, letI := (D d).topology; ∀ v : (LT x ρ).obj,
      (LT x ρ).obj.representation (coverScalarPower ((𝒢) d) n (ϖ)) v = zf x • v)
    (Z₁ : KPFamilyRep (KK) H c ε D (3 * d)) (hZ₁ : letI := (D (3 * d)).topology; Z₁.obj.IsIrreducible)
    (m₁ : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform 3 d hd))
    (ω₁ : Subgroup.center ((𝒢) (3 * d)).Extension →* ℂˣ)
    (hJ₁ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 3 d hd) n ((𝒢) (3 * d)) hn
      (D (3 * d)) ε (fun i => (KK) ((BlockShape.uniform 3 d hd).size i)) H c m₁ hA
      (fun i => D ((BlockShape.uniform 3 d hd).size i)) (by norm_num)
      (fun j => LT (![x₀, x₀ + s₀, x₀ + s₀ + s₀] j) ρ) ω₁
      ((kpNormalizedJacquet ((𝒢) (3 * d)) (D (3 * d)) hn ε (BlockShape.uniform 3 d hd)).obj Z₁))
    (ω : Subgroup.center ((𝒢) ((3 + 1) * d)).Extension →* ℂˣ)
    (P : KPFamilyRep (KK) H c ε D ((3 + 1) * d))
    (hP : IsKPInducedProduct hn hA (KK) H c D ε
      (kpPairCoarseShape (p := 3) (q := 1) (by norm_num) Nat.one_pos hd) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos (by norm_num) hd) (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 3 1 d) Z₁
        (RC (LT (x₀ + s₀) ρ))) ω P)
    (T : KPFamilyRep (KK) H c ε D ((3 + 1) * d))
    (hT : letI := (D ((3 + 1) * d)).topology; T.obj.IsIrreducible)
    (j : T.obj ⟶ P.obj)
    (hj : letI := (D ((3 + 1) * d)).topology; Function.Injective (SmoothRep.hom j)) :
    letI := (D ((3 + 1) * d)).topology
    letI := (D ((3 + 1) * d)).isTopologicalGroup
    ∃ hfinT : ((JU4).obj (SmoothRep.pullback (kW4) T.obj)).HasFiniteLength,
      2 ≤ SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd
        (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
          (Nat.mul_pos (show 0 < 3 + 1 by omega) hd) (BlockShape.uniform (3 + 1) d hd)) (ϖ)
        (zlB)) ⟨_, hfinT⟩ := by
  let : TopologicalSpace ((𝒢) d).Extension := (D d).topology
  let : TopologicalSpace ((𝒢) (1 * d)).Extension := (D (1 * d)).topology
  let : TopologicalSpace ((𝒢) (2 * d)).Extension := (D (2 * d)).topology
  let : TopologicalSpace ((𝒢) (3 * d)).Extension := (D (3 * d)).topology
  let : TopologicalSpace ((𝒢) ((2 + 1) * d)).Extension := (D ((2 + 1) * d)).topology
  let : TopologicalSpace ((𝒢) ((3 + 1) * d)).Extension := (D ((3 + 1) * d)).topology
  let : IsTopologicalGroup ((𝒢) ((3 + 1) * d)).Extension :=
    (D ((3 + 1) * d)).isTopologicalGroup
  have hcalc := kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc
    ψ hψ D ε
  have hLirr : ∀ x : ℝ, letI := (D d).topology; (LT x ρ).obj.IsIrreducible := fun x =>
    (kpRealPowerTwist_isIrreducible_iff (inl ((𝒢) d)) (projection ((𝒢) d))
      (D d).continuous_projection (projection_inl ((𝒢) d)) ε _ ρ).mpr hirr
  have hLq : ∀ x : ℝ, IsKPQuasicuspidal ((𝒢) d) (D d) hn (LT x ρ).obj.representation := fun x =>
    (isKPQuasicuspidal_realPowerTwist_iff ((𝒢) d) (D d) hn _ ρ.obj.representation).mpr hq
  have hb₁ := rankCastRep_isIrreducible (KK) H c ε D (Nat.one_mul d).symm _ (hLirr (x₀ + s₀))
  have ha₁ := rankCastRep_isIrreducible (KK) H c ε D (Nat.one_mul d).symm _ (hLirr x₀)
  -- `Z₁` embeds in a product `x × y`
  obtain ⟨x', y', hx', hy', hJx', hJy', ω₃, P₃, hP₃, hZP₃⟩ := kpPair_decomposition hζ H hH hn hA
    c hc ψ hψ D ε (p := 1) (q := 2) Nat.one_pos Nat.two_pos hd Z₁ hZ₁
    (fun i : Fin (1 + 2) => LT (![x₀, x₀ + s₀, x₀ + s₀ + s₀] i) ρ) (fun _ => hLirr _)
    (fun _ => hLq _) m₁ ω₁ hJ₁
  obtain ⟨ωx, hJx⟩ := hJx' (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
    (Nat.mul_pos Nat.one_pos hd) (BlockShape.uniform 1 d hd))
  have hJx2 := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun _ : Fin (BlockShape.uniform 1 d hd).length => LT x₀ ρ) (by
      funext j
      obtain ⟨_ | k, hk⟩ := j
      · rfl
      · exact absurd hk (by change ¬ k + 1 < 1; omega)) hJx
  have hw := isKPWeaklyEquivalent_rankCastRep_of_uniformOne hζ H hH hn hA c hc ψ hψ D ε hd
    (LT x₀ ρ) (hLirr x₀) x' hx' _ ωx hJx2
  have hP₃' : IsKPInducedProduct hn hA (KK) H c D ε
      (kpPairCoarseShape (p := 1) (q := 2) Nat.one_pos Nat.two_pos hd) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos Nat.two_pos hd) (kpPair_rank_sum 1 2 d)
        (RC (LT x₀ ρ)) y') ω₃ P₃ := by
    obtain ⟨m, τ, hτ, e⟩ := hP₃
    refine ⟨m, τ, IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences _ n _ hn
      (D ((1 + 2) * d)) ε _ H c m hA _ Nat.zero_lt_two ?_ hτ, e⟩
    intro i
    fin_cases i
    · exact hw
    · exact (isKPWeaklyEquivalent_equivalence _ _ _ _ _ _ _).refl y'
  obtain ⟨ωy, hJy⟩ := hJy' (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
    (Nat.mul_pos Nat.two_pos hd) (BlockShape.uniform 2 d hd))
  have hJy2 := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 2 d hd).length =>
      LT (![x₀ + s₀, x₀ + s₀ + s₀] j) ρ) (by
      funext j
      obtain ⟨_ | _ | k, hk⟩ := j
      · rfl
      · rfl
      · exact absurd hk (by change ¬ k + 1 + 1 < 2; omega)) hJy
  obtain ⟨ωb, hJb⟩ := rankCastRep_uniformOne_tensor hζ H hH hn hA c hc ψ hψ D ε hd
    (LT (x₀ + s₀) ρ) (hLirr _)
  obtain ⟨ωa, hJa⟩ := rankCastRep_uniformOne_tensor hζ H hH hn hA c hc ψ hψ D ε hd
    (LT x₀ ρ) (hLirr _)
  -- `W = y × b` is irreducible, with uniform Jacquet module of length three
  obtain ⟨ωW, W', hW'⟩ := hcalc.exists_character_pair (Nat.mul_pos Nat.two_pos hd)
    (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 2 1 d) hy' hb₁
  have hW'irr := kpLine_first_isIrreducible hζ H hH hn hA c hc ψ hψ D ε hd ρ hirr hq hexp
    (x₀ + s₀) y' hy' _ ωy hJy2 _ hb₁ _ ωb hJb ωW W' hW'
  have hJyW := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 2 d hd).length =>
      (fun i : Fin (2 + 1) => LT (![x₀ + s₀, x₀ + s₀ + s₀, x₀ + s₀] i) ρ)
        ⟨j, by have := j.isLt; change (j : ℕ) < 2 at this; omega⟩) (by
      funext j
      obtain ⟨_ | _ | k, hk⟩ := j
      · rfl
      · rfl
      · exact absurd hk (by change ¬ k + 1 + 1 < 2; omega)) hJy2
  have hJbW := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 1 d hd).length =>
      (fun i : Fin (2 + 1) => LT (![x₀ + s₀, x₀ + s₀ + s₀, x₀ + s₀] i) ρ)
        ⟨2 + j, by have := j.isLt; change (j : ℕ) < 1 at this; omega⟩) (by
      funext j
      obtain ⟨_ | k, hk⟩ := j
      · rfl
      · exact absurd hk (by change ¬ k + 1 < 1; omega)) hJb
  obtain ⟨-, -, -, -, -, hlenW, -⟩ := kpPairProduct_words hζ H hH hn hA c hc ψ hψ D ε
    Nat.two_pos Nat.one_pos hd kpMetaplecticTensorJacquetLength
    (fun i : Fin (2 + 1) => LT (![x₀ + s₀, x₀ + s₀ + s₀, x₀ + s₀] i) ρ) (fun _ => hLq _) y' _
    hy' hb₁ _ ωy hJyW _ ωb hJbW
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos (by norm_num) hd)
      (BlockShape.uniform (2 + 1) d hd)) (ϖ)
    (fun i : Fin (2 + 1) => zf (![x₀ + s₀, x₀ + s₀ + s₀, x₀ + s₀] i)) (fun i => hzf _) ωW W' hW'
  have hW'len : repLength ((kpNormalizedJacquet ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn ε
      (BlockShape.uniform (2 + 1) d hd)).obj W').obj.representation = (3 : ℕ) := by
    have e := kpNormalizedJacquetShapeIso ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn ε
      (BlockShape.leviRootSubsetEquiv ((2 + 1) * d) (BlockShape.uniform (2 + 1) d hd))
      (kpRootShape_leviRootSubsetEquiv _ _) W'
    refine (FiniteLengthAssembly.length_comp_surjective _
      (kpShapeLeviEquiv ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d))
        (BlockShape.leviRootSubsetEquiv ((2 + 1) * d) (BlockShape.uniform (2 + 1) d hd))
        (kpRootShape_leviRootSubsetEquiv _ _)).toMonoidHom
      (kpShapeLeviEquiv ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d))
        (BlockShape.leviRootSubsetEquiv ((2 + 1) * d) (BlockShape.uniform (2 + 1) d hd))
        (kpRootShape_leviRootSubsetEquiv _ _)).surjective).trans ?_
    exact (repLength_congr (SmoothRep.equivOfIso e)).trans (hlenW.trans (by decide))
  -- the products at the central character `ω`
  obtain ⟨hgen, hsc⟩ := hcalc.pair_scalar (Nat.mul_pos (show 0 < 3 by norm_num) hd)
    (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 3 1 d) hZ₁ hb₁ hP
  obtain ⟨-, hsc₃⟩ := hcalc.pair_scalar (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos Nat.two_pos hd)
    (kpPair_rank_sum 1 2 d) ha₁ hy' hP₃'
  have hvZ := fun z => IsKPInducedProduct.kpScalarPowerValue_of_isSubrepresentation hP₃' hZ₁
    hZP₃ z
  obtain ⟨Q₃, hQ₃⟩ := hcalc.exists_triple (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos Nat.two_pos hd)
    (Nat.mul_pos Nat.one_pos hd) (kpTriple_rank_sum 1 2 1 d) ha₁ hy' hb₁ hgen
    (fun z => (hsc z).trans (by rw [hvZ z, hsc₃ z]))
  obtain ⟨-, hscW⟩ := hcalc.pair_scalar (Nat.mul_pos Nat.two_pos hd) (Nat.mul_pos Nat.one_pos hd)
    (kpPair_rank_sum 2 1 d) hy' hb₁ hW'
  have hvW := fun z => IsKPInducedProduct.kpScalarPowerValue_of_isSubrepresentation hW' hW'irr
    (SmoothRep.isSubrepresentation_self _) z
  obtain ⟨PW, hPW⟩ := hcalc.exists_pair (Nat.mul_pos Nat.one_pos hd)
    (Nat.mul_pos (show 0 < 2 + 1 by omega) hd) (kpPair_rank_sum 1 (2 + 1) d) ha₁ hW'irr hgen
    (fun z => (hsc z).trans (by rw [hvZ z, hsc₃ z, hvW z, hscW z, mul_assoc]))
  obtain ⟨ω₅, hb₁s⟩ := hcalc.exists_oneBlock_self (Nat.mul_pos Nat.one_pos hd) hb₁
  obtain ⟨ω₄, ha₁s⟩ := hcalc.exists_oneBlock_self (Nat.mul_pos Nat.one_pos hd) ha₁
  have hPQ := (hcalc.assoc.leftTriple (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos Nat.two_pos hd)
    (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 1 2 d) (kpPair_rank_sum 3 1 d) ha₁ hy' hb₁
    hZ₁ hP₃' hb₁s hP hQ₃).1 hZP₃
  obtain ⟨eQ⟩ := (hcalc.assoc.rightTriple (Nat.mul_pos Nat.one_pos hd)
    (Nat.mul_pos Nat.two_pos hd) (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 2 1 d)
    (kpPair_rank_sum 1 (2 + 1) d) ha₁ hy' hb₁ hW'irr ha₁s hW' hPW hQ₃).2.2 ⟨Iso.refl _⟩
  -- the words of `Q`
  let mU4 := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
    (Nat.mul_pos (show 0 < 3 + 1 by omega) hd) (BlockShape.uniform (3 + 1) d hd)
  have hJaQ := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 1 d hd).length =>
      (lamQ) ⟨j, by have := j.isLt; change (j : ℕ) < 1 at this; omega⟩) (by
      funext j
      obtain ⟨_ | k, hk⟩ := j
      · rfl
      · exact absurd hk (by change ¬ k + 1 < 1; omega)) hJa
  have hJyQ := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 2 d hd).length =>
      (lamQ) ⟨1 + j, by have := j.isLt; change (j : ℕ) < 2 at this; omega⟩) (by
      funext j
      obtain ⟨_ | _ | k, hk⟩ := j
      · rfl
      · rfl
      · exact absurd hk (by change ¬ k + 1 + 1 < 2; omega)) hJy2
  have hJbQ := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 1 d hd).length =>
      (lamQ) ⟨1 + 2 + j, by have := j.isLt; change (j : ℕ) < 1 at this; omega⟩) (by
      funext j
      obtain ⟨_ | k, hk⟩ := j
      · rfl
      · exact absurd hk (by change ¬ k + 1 < 1; omega)) hJb
  obtain ⟨hfinQ, WQ, hWQ, hWscQ, hcountQ, -⟩ := kpTripleProduct_words hζ H hH hn hA c hc ψ hψ D ε
    (p := 1) (q := 2) (r := 1) Nat.one_pos Nat.two_pos Nat.one_pos hd
    kpMetaplecticTensorJacquetLength (lamQ) (fun _ => hLq _) _ y' _ ha₁ hy' hb₁ _ ωa hJaQ _ ωy
    hJyQ _ ωb hJbQ mU4 (ϖ) (zlQ) (fun i => hzf _) ω Q₃ hQ₃
  -- `T` embeds in the product of `a` and `W`
  have eJ := (JU4).mapIso ((SmoothRep.pullbackFunctor (kW4)).mapIso
    ((ObjectProperty.ι _).mapIso eQ))
  have hfinPW : ((JU4).obj (SmoothRep.pullback (kW4) PW.obj)).HasFiniteLength :=
    IsFiniteLength.of_surjective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
      (SmoothRep.hom eJ.inv)) hfinQ (SmoothRep.equivOfIso eJ.symm).surjective
  obtain ⟨jP, hjP⟩ := hPQ
  have hjT : Function.Injective (SmoothRep.hom (j ≫ jP ≫
      ((ObjectProperty.ι _).mapIso eQ.symm).hom)) := fun u v huv =>
    hj (hjP ((SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso eQ.symm)).injective huv))
  obtain ⟨hfinT, hF⟩ := kpPair_sub_jacquet_count_ge hζ H hH hn hA c hc ψ hψ D ε (q := 2 + 1)
    (by norm_num) hd (LT x₀ ρ) _ ha₁ _ ωa hJa W' hW'irr 3 hW'len mU4 (ϖ) (zf x₀) (hzf x₀) ω PW
    hPW hfinPW T hT _ hjT
  have hk4 : ∀ k : Fin (1 + 2 + 1), k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hperm : ∀ e : Equiv.Perm (Fin (1 + 2 + 1)), e 0 = 0 → e.symm 1 < e.symm 2 →
      e = 1 ∨ (e 1 = 1 ∧ e 2 = 3 ∧ e 3 = 2) ∨ (e 1 = 3 ∧ e 2 = 1 ∧ e 3 = 2) := by decide
  have key : ∀ B : ℤ, (3 : ℤ) ≤ SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU4 (ϖ)
      (zlB)) ⟨_, hfinT⟩ + B → B ≤ 1 →
      2 ≤ SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU4 (ϖ) (zlB)) ⟨_, hfinT⟩ := by
    intro B h1 h2
    omega
  refine ⟨hfinT, key _ (hF _) ?_⟩
  refine (le_of_eq (SmoothRep.ClassCount.count_eq_of_iso _ _ ⟨_, hfinQ⟩ eJ)).trans ?_
  refine (hcountQ _).trans ?_
  have hone : ∀ e : Equiv.Perm (Fin (1 + 2 + 1)),
      IsKPUniformBlockShuffle hd (BlockShape.leviRootSubsetEquiv ((1 + 2 + 1) * d)
        (kpTripleCoarseShape Nat.one_pos Nat.two_pos Nat.one_pos hd)) e.symm ∧
        (¬ (kpScalarWordClass (D := D) hd mU4 (ϖ) (zlB))
            (SmoothRep.irreducibleIsoClass (WQ e) (hWQ e)) ∧
          SmoothRep.ClassCount.classPred
            (fun X => HasKPScalarAt (D := D) hd mU4 (ϖ) X ⟨0, by omega⟩ (zf x₀))
            (fun e h => h.of_iso (D := D) hd mU4 (ϖ) e)
            (SmoothRep.irreducibleIsoClass (WQ e) (hWQ e))) → e = 1 := by
    intro e he
    obtain ⟨hsh, hncl, hfirst⟩ := he
    have : (WQ e).representation.IsIrreducible := hWQ e
    have hne := CuspidalSupport.nontrivial_of_isIrreducible (WQ e).representation
    have h0 : (zlQ) (e 0) = zf x₀ := HasKPScalarAt.eq_of_nontrivial (D := D) hd mU4 (ϖ) (hWscQ e 0) hfirst
    have he0 : e 0 = 0 := by
      have h := hzinj h0
      rcases hk4 (e 0) with h' | h' | h' | h' <;> rw [h'] at h
      · exact h'
      · change x₀ + s₀ = x₀ at h
        linarith [hexp.1]
      · change x₀ + s₀ + s₀ = x₀ at h
        linarith [hexp.1]
      · change x₀ + s₀ = x₀ at h
        linarith [hexp.1]
    have h12 := IsKPUniformBlockShuffle.triple_lt Nat.one_pos Nat.two_pos Nat.one_pos hd hsh
      (i := 1) (j := 2) (by decide) (Or.inr (Or.inl ⟨by decide, by decide⟩))
    rcases hperm e he0 h12 with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact h
    · exfalso
      apply hncl
      refine (kpScalarWordClass_iff_of_hasKPScalarAt H hn hA c hc ψ D hd mU4 (ϖ) (WQ e) (hWQ e)
        (fun i => (zlQ) (e i)) (zlB) (hWscQ e)).mpr ?_
      intro i
      rcases hk4 i with rfl | rfl | rfl | rfl
      · rw [he0]; show zf x₀ = zf x₀; rfl
      · rw [h1]; show zf (x₀ + s₀) = zf (x₀ + s₀); rfl
      · rw [h2]; show zf (x₀ + s₀) = zf (x₀ + s₀); rfl
      · rw [h3]; show zf (x₀ + s₀ + s₀) = zf (x₀ + s₀ + s₀); rfl
    · exfalso
      apply hncl
      refine (kpScalarWordClass_iff_of_hasKPScalarAt H hn hA c hc ψ D hd mU4 (ϖ) (WQ e) (hWQ e)
        (fun i => (zlQ) (e i)) (zlB) (hWscQ e)).mpr ?_
      intro i
      rcases hk4 i with rfl | rfl | rfl | rfl
      · rw [he0]; show zf x₀ = zf x₀; rfl
      · rw [h1]; show zf (x₀ + s₀) = zf (x₀ + s₀); rfl
      · rw [h2]; show zf (x₀ + s₀) = zf (x₀ + s₀); rfl
      · rw [h3]; show zf (x₀ + s₀ + s₀) = zf (x₀ + s₀ + s₀); rfl
  norm_cast
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  rw [hone e₁ he₁, hone e₂ he₂]

set_option maxHeartbeats 16000000 in
open Classical in
include hζ hH hψ in
/-- **Irreducibility of `Z(ρν^x, ρν^{x+s₀}, ρν^{x+2s₀}) × ρν^{x+s₀}`** (Lapid and Mínguez, proof of
Lemma A.7, the case `[-1, 1] × [0]`). Let `ρ` be irreducible quasicuspidal of rank `d` with
reducibility exponent `s₀`, let `Z₁` be irreducible of rank `3 d` with uniform Jacquet word
`a b c` (`a = ρν^x`, `b = ρν^{x+s₀}`, `c = ρν^{x+2s₀}`) and `Z₂` irreducible of rank `d` with
uniform Jacquet word `b`. Every product `P` of `(Z₁, Z₂)` is irreducible: the uniform Jacquet module
of `P` is `a b c b + 2 · a b b c + b a b c`; an irreducible subrepresentation `T` carries
`a b c b` and `a b b c` twice (`kpLine_middle_sub_count`), so an irreducible quotient of `P / T`
would have the single word `b a b c`, and its first three letters `b a b` are excluded by
`kpLine_false_of_word_down`. -/
theorem kpLine_middle_isIrreducible (ρ : KPFamilyRep (KK) H c ε D d)
    (hirr : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D d).topology; IsKPQuasicuspidal ((𝒢) d) (D d) hn ρ.obj.representation)
    {s₀ : ℝ} (hexp : IsKPReducibilityExponent hn hA (KK) H c D ε hd ρ s₀) (x₀ : ℝ)
    (Z₁ : KPFamilyRep (KK) H c ε D (3 * d)) (hZ₁ : letI := (D (3 * d)).topology; Z₁.obj.IsIrreducible)
    (m₁ : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform 3 d hd))
    (ω₁ : Subgroup.center ((𝒢) (3 * d)).Extension →* ℂˣ)
    (hJ₁ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 3 d hd) n ((𝒢) (3 * d)) hn
      (D (3 * d)) ε (fun i => (KK) ((BlockShape.uniform 3 d hd).size i)) H c m₁ hA
      (fun i => D ((BlockShape.uniform 3 d hd).size i)) (by norm_num)
      (fun j => LT (![x₀, x₀ + s₀, x₀ + s₀ + s₀] j) ρ) ω₁
      ((kpNormalizedJacquet ((𝒢) (3 * d)) (D (3 * d)) hn ε (BlockShape.uniform 3 d hd)).obj Z₁))
    (Z₂ : KPFamilyRep (KK) H c ε D (1 * d)) (hZ₂ : letI := (D (1 * d)).topology; Z₂.obj.IsIrreducible)
    (m₂ : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform 1 d hd))
    (ω₂ : Subgroup.center ((𝒢) (1 * d)).Extension →* ℂˣ)
    (hJ₂ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 1 d hd) n ((𝒢) (1 * d)) hn
      (D (1 * d)) ε (fun i => (KK) ((BlockShape.uniform 1 d hd).size i)) H c m₂ hA
      (fun i => D ((BlockShape.uniform 1 d hd).size i)) Nat.one_pos (fun _ => LT (x₀ + s₀) ρ) ω₂
      ((kpNormalizedJacquet ((𝒢) (1 * d)) (D (1 * d)) hn ε (BlockShape.uniform 1 d hd)).obj Z₂))
    (ω : Subgroup.center ((𝒢) ((3 + 1) * d)).Extension →* ℂˣ)
    (P : KPFamilyRep (KK) H c ε D ((3 + 1) * d))
    (hP : IsKPInducedProduct hn hA (KK) H c D ε
      (kpPairCoarseShape (p := 3) (q := 1) (by norm_num) Nat.one_pos hd) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos (by norm_num) hd) (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 3 1 d) Z₁ Z₂)
      ω P) :
    letI := (D ((3 + 1) * d)).topology; P.obj.IsIrreducible := by
  let : TopologicalSpace ((𝒢) d).Extension := (D d).topology
  let : TopologicalSpace ((𝒢) (1 * d)).Extension := (D (1 * d)).topology
  let : TopologicalSpace ((𝒢) (3 * d)).Extension := (D (3 * d)).topology
  let : TopologicalSpace ((𝒢) ((3 + 1) * d)).Extension := (D ((3 + 1) * d)).topology
  let : IsTopologicalGroup ((𝒢) ((3 + 1) * d)).Extension :=
    (D ((3 + 1) * d)).isTopologicalGroup
  have hs₀ := hexp.1
  have hLirr : ∀ x : ℝ, letI := (D d).topology; (LT x ρ).obj.IsIrreducible := fun x =>
    (kpRealPowerTwist_isIrreducible_iff (inl ((𝒢) d)) (projection ((𝒢) d))
      (D d).continuous_projection (projection_inl ((𝒢) d)) ε _ ρ).mpr hirr
  have hLq : ∀ x : ℝ, IsKPQuasicuspidal ((𝒢) d) (D d) hn (LT x ρ).obj.representation := fun x =>
    (isKPQuasicuspidal_realPowerTwist_iff ((𝒢) d) (D d) hn _ ρ.obj.representation).mpr hq
  obtain ⟨zf, hzinj, hzf⟩ := exists_kpLine_scalar_injective H hn hA c hc ψ D ε hd ρ hirr
  have hb₁ := rankCastRep_isIrreducible (KK) H c ε D (Nat.one_mul d).symm _ (hLirr (x₀ + s₀))
  -- replace `Z₂` by `b`
  have hw₂ := isKPWeaklyEquivalent_rankCastRep_of_uniformOne hζ H hH hn hA c hc ψ hψ D ε hd
    (LT (x₀ + s₀) ρ) (hLirr _) Z₂ hZ₂ m₂ ω₂ hJ₂
  have hP' : IsKPInducedProduct hn hA (KK) H c D ε
      (kpPairCoarseShape (p := 3) (q := 1) (by norm_num) Nat.one_pos hd) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos (by norm_num) hd) (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 3 1 d) Z₁
        (RC (LT (x₀ + s₀) ρ))) ω P := by
    obtain ⟨m, τ, hτ, e⟩ := hP
    refine ⟨m, τ, IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences _ n _ hn
      (D ((3 + 1) * d)) ε _ H c m hA _ Nat.zero_lt_two ?_ hτ, e⟩
    intro i
    fin_cases i
    · exact (isKPWeaklyEquivalent_equivalence _ _ _ _ _ _ _).refl Z₁
    · exact hw₂
  -- the words of `P`
  obtain ⟨ωb, hJb⟩ := rankCastRep_uniformOne_tensor hζ H hH hn hA c hc ψ hψ D ε hd
    (LT (x₀ + s₀) ρ) (hLirr _)
  have hJxP := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 3 d hd).length =>
      (lamP) ⟨j, by have := j.isLt; change (j : ℕ) < 3 at this; omega⟩) (by
      funext j
      obtain ⟨_ | _ | _ | k, hk⟩ := j
      · rfl
      · rfl
      · rfl
      · exact absurd hk (by change ¬ k + 1 + 1 + 1 < 3; omega)) hJ₁
  have hJyP := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 1 d hd).length =>
      (lamP) ⟨3 + j, by have := j.isLt; change (j : ℕ) < 1 at this; omega⟩) (by
      funext j
      obtain ⟨_ | k, hk⟩ := j
      · rfl
      · exact absurd hk (by change ¬ k + 1 < 1; omega)) hJb
  obtain ⟨A0, -, hc0, -, hsubP, -, hfin, W, hW, hWsc, hWt, hcount, hPCL⟩ := kpPairProduct_words hζ H
    hH hn hA c hc ψ hψ D ε (p := 3) (q := 1) (by norm_num) Nat.one_pos hd
    kpMetaplecticTensorJacquetLength (lamP) (fun _ => hLq _) Z₁ _ hZ₁ hb₁ m₁ ω₁ hJxP _ ωb hJyP (MU4)
    (ϖ) (zlP) (fun i => hzf _) ω P hP'
  have hWQ : ∀ e (μ : Fin (3 + 1) → ℂ), (QW μ) (SmoothRep.irreducibleIsoClass (W e) (hW e)) ↔
      ∀ i, (zlP) (e i) = μ i := fun e μ =>
    kpScalarWordClass_iff_of_hasKPScalarAt H hn hA c hc ψ D hd (MU4) (ϖ) (W e) (hW e)
      (fun i => (zlP) (e i)) μ (hWsc e)
  -- the shuffles of `(3, 1)`
  have hshape : ∀ e : Equiv.Perm (Fin (3 + 1)), e.symm 0 < e.symm 1 → e.symm 1 < e.symm 2 →
      e = 1 ∨ (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 3 ∧ e 3 = 2) ∨ (e 0 = 0 ∧ e 1 = 3 ∧ e 2 = 1 ∧ e 3 = 2) ∨
        (e 0 = 3 ∧ e 1 = 0 ∧ e 2 = 1 ∧ e 3 = 2) := by decide
  have hk4 : ∀ k : Fin (3 + 1), k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hsh : ∀ e : Equiv.Perm (Fin (3 + 1)), IsKPUniformBlockShuffle hd
      (BlockShape.leviRootSubsetEquiv ((3 + 1) * d)
        (kpPairCoarseShape (p := 3) (q := 1) (by norm_num) Nat.one_pos hd)) e.symm →
      e.symm 0 < e.symm 1 ∧ e.symm 1 < e.symm 2 := fun e h =>
    ⟨IsKPUniformBlockShuffle.pair_lt (show 0 < 3 by norm_num) Nat.one_pos hd h (i := 0) (j := 1)
      (by decide) (Or.inl (by decide)),
     IsKPUniformBlockShuffle.pair_lt (show 0 < 3 by norm_num) Nat.one_pos hd h (i := 1) (j := 2)
      (by decide) (Or.inl (by decide))⟩
  -- the class of each shuffle word
  have hw1 : (QW (zlP)) (SmoothRep.irreducibleIsoClass (W 1) (hW 1)) :=
    (hWQ 1 _).mpr fun i => rfl
  have hwB : ∀ e : Equiv.Perm (Fin (3 + 1)), e 0 = 0 → e 3 = 2 → (e 1 = 1 ∧ e 2 = 3 ∨
      e 1 = 3 ∧ e 2 = 1) → (QW (zlB)) (SmoothRep.irreducibleIsoClass (W e) (hW e)) := by
    intro e h0 h3 h12
    refine (hWQ e _).mpr fun i => ?_
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hk4 i with rfl | rfl | rfl | rfl
    · rw [h0]; show zf x₀ = zf x₀; rfl
    · rw [h1]; show zf (x₀ + s₀) = zf (x₀ + s₀); rfl
    · rw [h2]; show zf (x₀ + s₀) = zf (x₀ + s₀); rfl
    · rw [h3]; show zf (x₀ + s₀ + s₀) = zf (x₀ + s₀ + s₀); rfl
    · rw [h0]; show zf x₀ = zf x₀; rfl
    · rw [h1]; show zf (x₀ + s₀) = zf (x₀ + s₀); rfl
    · rw [h2]; show zf (x₀ + s₀) = zf (x₀ + s₀); rfl
    · rw [h3]; show zf (x₀ + s₀ + s₀) = zf (x₀ + s₀ + s₀); rfl
  have hwC : ∀ e : Equiv.Perm (Fin (3 + 1)), e 0 = 3 → e 1 = 0 → e 2 = 1 → e 3 = 2 →
      (QW (zlC)) (SmoothRep.irreducibleIsoClass (W e) (hW e)) := by
    intro e h0 h1 h2 h3
    refine (hWQ e _).mpr fun i => ?_
    rcases hk4 i with rfl | rfl | rfl | rfl
    · rw [h0]; show zf (x₀ + s₀) = zf (x₀ + s₀); rfl
    · rw [h1]; show zf x₀ = zf x₀; rfl
    · rw [h2]; show zf (x₀ + s₀) = zf (x₀ + s₀); rfl
    · rw [h3]; show zf (x₀ + s₀ + s₀) = zf (x₀ + s₀ + s₀); rfl
  -- real distinctness of the scalars at a position
  have hreal : ∀ e : Equiv.Perm (Fin (3 + 1)), ∀ μ : Fin (3 + 1) → ℝ, ∀ i : Fin (3 + 1),
      (QW (fun k => zf (μ k))) (SmoothRep.irreducibleIsoClass (W e) (hW e)) →
      (![x₀, x₀ + s₀, x₀ + s₀ + s₀, x₀ + s₀] : Fin (3 + 1) → ℝ) (e i) = μ i := fun e μ i h =>
    hzinj ((hWQ e _).mp h i)
  -- bounds on the counts of `P`
  have hP1 : SmoothRep.ClassCount.count (QW (zlP)) ⟨_, hfin⟩ ≤ 1 := by
    refine (hcount _).trans ?_
    norm_cast
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
    have hone : ∀ e : Equiv.Perm (Fin (3 + 1)), IsKPUniformBlockShuffle hd
        (BlockShape.leviRootSubsetEquiv ((3 + 1) * d)
          (kpPairCoarseShape (p := 3) (q := 1) (by norm_num) Nat.one_pos hd)) e.symm →
        (QW (zlP)) (SmoothRep.irreducibleIsoClass (W e) (hW e)) → e = 1 := by
      intro e hs hcl
      obtain ⟨h01, h12⟩ := hsh e hs
      rcases hshape e h01 h12 with h | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · exact h
      · have h := hreal e _ 2 hcl
        rw [h2] at h
        change x₀ + s₀ = x₀ + s₀ + s₀ at h
        linarith
      · have h := hreal e _ 2 hcl
        rw [h2] at h
        change x₀ + s₀ = x₀ + s₀ + s₀ at h
        linarith
      · have h := hreal e _ 0 hcl
        rw [h0] at h
        change x₀ + s₀ = x₀ at h
        linarith
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    rw [hone e₁ he₁.1 he₁.2, hone e₂ he₂.1 he₂.2]
  have hP2 : SmoothRep.ClassCount.count (QW (zlB)) ⟨_, hfin⟩ ≤ 2 := by
    refine (hcount _).trans ?_
    norm_cast
    have hcard : (Finset.univ.filter (fun e : Equiv.Perm (Fin (3 + 1)) =>
        e 0 = 0 ∧ e 3 = 2)).card = 2 := by decide
    refine (Finset.card_le_card ?_).trans hcard.le
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨hs, hcl⟩ := he
    obtain ⟨h01, h12⟩ := hsh e hs
    rcases hshape e h01 h12 with h | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · subst h
      have h := hreal 1 _ 2 hcl
      change x₀ + s₀ + s₀ = x₀ + s₀ at h
      linarith
    · exact ⟨h0, h3⟩
    · exact ⟨h0, h3⟩
    · have h := hreal e _ 0 hcl
      rw [h0] at h
      change x₀ + s₀ = x₀ at h
      linarith
  have hP3 : SmoothRep.ClassCount.count (QW (zlC)) ⟨_, hfin⟩ ≤ 1 := by
    refine (hcount _).trans ?_
    norm_cast
    have hcard : (Finset.univ.filter (fun e : Equiv.Perm (Fin (3 + 1)) =>
        e 0 = 3 ∧ e 1 = 0 ∧ e 2 = 1)).card = 1 := by decide
    refine (Finset.card_le_card ?_).trans hcard.le
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨hs, hcl⟩ := he
    obtain ⟨h01, h12⟩ := hsh e hs
    rcases hshape e h01 h12 with h | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · subst h
      have h := hreal 1 _ 0 hcl
      change x₀ = x₀ + s₀ at h
      linarith
    · have h := hreal e _ 0 hcl
      rw [h0] at h
      change x₀ = x₀ + s₀ at h
      linarith
    · have h := hreal e _ 0 hcl
      rw [h0] at h
      change x₀ = x₀ + s₀ at h
      linarith
    · exact ⟨h0, h1, h2⟩
  have hP4 : SmoothRep.ClassCount.count (fun z => ¬ (QW (zlP)) z ∧ ¬ (QW (zlB)) z ∧
      ¬ (QW (zlC)) z) ⟨_, hfin⟩ ≤ 0 := by
    refine (hcount _).trans (le_of_eq ?_)
    norm_cast
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨hs, hn1, hn2, hn3⟩ := he
    obtain ⟨h01, h12⟩ := hsh e hs
    rcases hshape e h01 h12 with h | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · subst h
      exact hn1 hw1
    · exact hn2 (hwB e h0 h3 (Or.inl ⟨h1, h2⟩))
    · exact hn2 (hwB e h0 h3 (Or.inr ⟨h1, h2⟩))
    · exact hn3 (hwC e h0 h1 h2 h3)
  have htot : ∀ X : SmoothRep.FiniteLengthObject.{0, u, u} ℂ
      (kpStandardLevi ((𝒢) ((3 + 1) * d)) (BlockShape.leviRootSubsetEquiv ((3 + 1) * d)
        (BlockShape.uniform (3 + 1) d hd))),
      SmoothRep.ClassCount.count (fun _ => True) X ≤
        SmoothRep.ClassCount.count (QW (zlP)) X + SmoothRep.ClassCount.count (QW (zlB)) X +
        SmoothRep.ClassCount.count (QW (zlC)) X +
        SmoothRep.ClassCount.count (fun z => ¬ (QW (zlP)) z ∧ ¬ (QW (zlB)) z ∧
          ¬ (QW (zlC)) z) X := by
    intro X
    rw [SmoothRep.ClassCount.count_split (fun _ => True) (QW (zlP)) X,
      SmoothRep.ClassCount.count_split (fun z => True ∧ ¬ (QW (zlP)) z) (QW (zlB)) X,
      SmoothRep.ClassCount.count_split (fun z => (True ∧ ¬ (QW (zlP)) z) ∧ ¬ (QW (zlB)) z)
        (QW (zlC)) X]
    have a1 := SmoothRep.ClassCount.count_mono (Q := fun z => True ∧ (QW (zlP)) z)
      (R := QW (zlP)) (fun _ h => h.2) X
    have a2 := SmoothRep.ClassCount.count_mono
      (Q := fun z => (True ∧ ¬ (QW (zlP)) z) ∧ (QW (zlB)) z) (R := QW (zlB)) (fun _ h => h.2) X
    have a3 := SmoothRep.ClassCount.count_mono
      (Q := fun z => ((True ∧ ¬ (QW (zlP)) z) ∧ ¬ (QW (zlB)) z) ∧ (QW (zlC)) z)
      (R := QW (zlC)) (fun _ h => h.2) X
    have a4 := SmoothRep.ClassCount.count_mono
      (Q := fun z => ((True ∧ ¬ (QW (zlP)) z) ∧ ¬ (QW (zlB)) z) ∧ ¬ (QW (zlC)) z)
      (R := fun z => ¬ (QW (zlP)) z ∧ ¬ (QW (zlB)) z ∧ ¬ (QW (zlC)) z)
      (fun _ h => ⟨h.1.1.2, h.1.2, h.2⟩) X
    omega
  have hsize : ∀ i, (kpRootShape ((3 + 1) * d) (BlockShape.leviRootSubsetEquiv ((3 + 1) * d)
      (BlockShape.uniform (3 + 1) d hd))).size i = d := by
    have h : ∀ (C : BlockShape ((3 + 1) * d)), C = BlockShape.uniform (3 + 1) d hd →
        ∀ i : Fin C.length, C.size i = d := by
      intro C h
      subst h
      intro i
      rfl
    exact h _ (kpRootShape_leviRootSubsetEquiv _ _)
  -- an irreducible subrepresentation `T` of `P`
  have hPfin : P.obj.HasFiniteLength := hP'.hasFiniteLength
  have : Nontrivial P.obj := hP'.nontrivial (Nat.mul_pos (show 0 < 3 + 1 by omega) hd)
  obtain ⟨T0, hT0, j, hj⟩ := Classification.SegmentHeadSupport.exists_irreducible_subrepresentation hPfin
  let T : KPFamilyRep (KK) H c ε D ((3 + 1) * d) :=
    ⟨T0, GenuineSmoothRep.property_of_injective _ ε j hj P.property⟩
  by_cases hsurj : Function.Surjective (SmoothRep.hom j)
  · exact SmoothRep.isIrreducible_of_iso
      (SmoothRep.mkIso (Representation.IntertwiningMap.ofBijective (SmoothRep.hom j) ⟨hj, hsurj⟩))
      hT0
  exfalso
  obtain ⟨hfinT, hT2⟩ := kpLine_middle_sub_count hζ H hH hn hA c hc ψ hψ D ε hd ρ hirr hq hexp x₀ zf
    hzinj hzf Z₁ hZ₁ m₁ ω₁ hJ₁ ω P hP' T hT0 j hj
  obtain ⟨hfinT', hT1'⟩ := hPCL T hT0 j hj
  have hT1 : 1 ≤ SmoothRep.ClassCount.count (QW (zlP)) ⟨_, hfinT⟩ := hT1'
  -- the quotient of `P` by `T`
  have hE := Derivative.LevelCalculus.isShortExact_mkQ j hj
  have hE' := Derivative.LevelCalculus.isShortExact_map
    (kpLeviJacquet_isExact ((𝒢) ((3 + 1) * d)) (D ((3 + 1) * d)) hn
      (Finset.subset_univ (BlockShape.leviRootSubsetEquiv ((3 + 1) * d)
        (BlockShape.uniform (3 + 1) d hd))))
    (show Derivative.LevelCalculus.IsShortExact ((SmoothRep.pullbackFunctor (kW4)).map j)
      ((SmoothRep.pullbackFunctor (kW4)).map (SmoothRep.mkQ P.obj (SmoothRep.hom j).range)) from
      ⟨hE.injective, hE.surjective, hE.exact⟩)
  have hfinq : ((JU4).obj (SmoothRep.pullback (kW4)
      (SmoothRep.quotient P.obj (SmoothRep.hom j).range))).HasFiniteLength :=
    IsFiniteLength.of_surjective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
      (SmoothRep.hom ((JU4).map ((SmoothRep.pullbackFunctor (kW4)).map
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
  let C : KPFamilyRep (KK) H c ε D ((3 + 1) * d) :=
    ⟨C0, GenuineSmoothRep.property_of_subquotient _ ε hC0P P.property⟩
  have hsqC := ExactSmoothTransport.map_isSubquotient (JU4)
    (kpLeviJacquet_isExact ((𝒢) ((3 + 1) * d)) (D ((3 + 1) * d)) hn _)
    (CuspidalSupportReduction.isSubquotient_pullback (kW4) hC0s)
  have hfinC : ((JU4).obj (SmoothRep.pullback (kW4) C.obj)).HasFiniteLength :=
    Aubert.General.RepresentedParabolic.hasFiniteLength_of_isSubquotient hfinq hsqC
  have hCq : ∀ Q, SmoothRep.ClassCount.count Q ⟨_, hfinC⟩ ≤
      SmoothRep.ClassCount.count Q ⟨_, hfinq⟩ :=
    fun Q => SmoothRep.ClassCount.count_le_of_isSubquotient Q ⟨_, hfinq⟩ ⟨_, hfinC⟩ hsqC
  have hsqCP := ExactSmoothTransport.map_isSubquotient (JU4)
    (kpLeviJacquet_isExact ((𝒢) ((3 + 1) * d)) (D ((3 + 1) * d)) hn _)
    (CuspidalSupportReduction.isSubquotient_pullback (kW4) hC0P)
  -- the counts of `C`
  have k1 := hsplit (QW (zlP))
  have k2 := hsplit (QW (zlB))
  have k3 := hsplit (QW (zlC))
  have k4 := hsplit (fun z => ¬ (QW (zlP)) z ∧ ¬ (QW (zlB)) z ∧ ¬ (QW (zlC)) z)
  have n1 := SmoothRep.ClassCount.count_nonneg (QW (zlP)) ⟨_, hfinq⟩
  have n2 := SmoothRep.ClassCount.count_nonneg (QW (zlB)) ⟨_, hfinq⟩
  have n3 := SmoothRep.ClassCount.count_nonneg (QW (zlC)) ⟨_, hfinT⟩
  have n4 := SmoothRep.ClassCount.count_nonneg
    (fun z => ¬ (QW (zlP)) z ∧ ¬ (QW (zlB)) z ∧ ¬ (QW (zlC)) z) ⟨_, hfinT⟩
  have n5 := SmoothRep.ClassCount.count_nonneg
    (fun z => ¬ (QW (zlP)) z ∧ ¬ (QW (zlB)) z ∧ ¬ (QW (zlC)) z) ⟨_, hfinq⟩
  have m1 := hCq (QW (zlP))
  have m2 := hCq (QW (zlB))
  have m3 := hCq (QW (zlC))
  have m4 := hCq (fun z => ¬ (QW (zlP)) z ∧ ¬ (QW (zlB)) z ∧ ¬ (QW (zlC)) z)
  have ht := htot ⟨_, hfinC⟩
  -- `C` has a nonzero uniform Jacquet module
  have hCIS : KPCuspidalInductionSubquotient ((𝒢) ((3 + 1) * d)) (D ((3 + 1) * d)) hn
      (Finset.subset_univ (BlockShape.leviRootSubsetEquiv ((3 + 1) * d)
        (BlockShape.uniform (3 + 1) d hd))) (SmoothRep.pullback (kW4) P.obj) := by
    obtain ⟨g, hg⟩ := hsubP
    exact ⟨A0, hc0, SmoothRep.isSubquotient_iff_exists.mpr ⟨_, g, 𝟙 _, hg, fun v => ⟨v, rfl⟩⟩⟩
  have hC0ne : Nontrivial (SmoothRep.pullback (kW4) C.obj) :=
    CuspidalSupport.QuasicuspidalEmbedding.nontrivial_of_isIrreducible C0.representation hC0
  have hntC := KPCuspidalInductionSubquotient.uniformJacquet_nontrivial ((𝒢) ((3 + 1) * d))
    (D ((3 + 1) * d)) hn hd hsize hCIS _
    (CuspidalSupportReduction.isSubquotient_pullback (kW4) hC0P) hC0ne
  have hirrC : ((JU4).obj (SmoothRep.pullback (kW4) C.obj)).IsIrreducible :=
    @SmoothRep.ClassCount.isIrreducible_of_count_le_one _ _ _ ⟨_, hfinC⟩ hntC (by omega)
  have hcl : ∀ Q, SmoothRep.ClassCount.count Q ⟨_, hfinC⟩ =
      if Q (SmoothRep.irreducibleIsoClass _ hirrC) then 1 else 0 :=
    fun Q => SmoothRep.ClassCount.count_irreducible Q _ hirrC
  have hQC : (QW (zlC)) (SmoothRep.irreducibleIsoClass _ hirrC) := by
    by_contra hn3
    by_cases hq1 : (QW (zlP)) (SmoothRep.irreducibleIsoClass _ hirrC)
    · have := hcl (QW (zlP))
      rw [ite_eq_left hq1] at this
      omega
    by_cases hq2 : (QW (zlB)) (SmoothRep.irreducibleIsoClass _ hirrC)
    · have := hcl (QW (zlB))
      rw [ite_eq_left hq2] at this
      omega
    have := hcl (fun z => ¬ (QW (zlP)) z ∧ ¬ (QW (zlB)) z ∧ ¬ (QW (zlC)) z)
    rw [ite_eq_left ⟨hq1, hq2, hn3⟩] at this
    omega
  -- the uniform Jacquet module of `C` is the word `b a b c`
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
  obtain ⟨-, hecl⟩ := he
  have hex : ∀ i, (![x₀, x₀ + s₀, x₀ + s₀ + s₀, x₀ + s₀] : Fin (3 + 1) → ℝ) (e i) =
      (![x₀ + s₀, x₀, x₀ + s₀, x₀ + s₀ + s₀] : Fin (3 + 1) → ℝ) i :=
    fun i => hreal e _ i (hecl ▸ hQC)
  obtain ⟨eW⟩ := (SmoothRep.irreducibleIsoClass_eq_iff _ _).mp hecl
  obtain ⟨Xe, hXe, ⟨ie⟩⟩ := hWt e
  obtain ⟨eC⟩ := nonempty_iso_of_pullback (kpShapeLeviEquiv ((𝒢) ((3 + 1) * d))
    (D ((3 + 1) * d)) (BlockShape.leviRootSubsetEquiv ((3 + 1) * d)
      (BlockShape.uniform (3 + 1) d hd)) (kpRootShape_leviRootSubsetEquiv _ _))
    (kpNormalizedJacquetShapeIso ((𝒢) ((3 + 1) * d)) (D ((3 + 1) * d)) hn ε
      (BlockShape.leviRootSubsetEquiv ((3 + 1) * d) (BlockShape.uniform (3 + 1) d hd))
      (kpRootShape_leviRootSubsetEquiv _ _) C ≪≫ eW.symm ≪≫ ie)
  have hJC := IsGenuineMetaplecticTensorProduct.of_iso
    (i := (ObjectProperty.isoMk _ eC).symm) (h := hXe)
  have hJC' := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun i : Fin (BlockShape.uniform (3 + 1) d hd).length =>
      LT (![x₀ + s₀, x₀, x₀ + s₀, x₀ + s₀ + s₀] i) ρ) (by
      funext i
      exact congrArg (fun t => LT t ρ) (hex i)) hJC
  -- the first three letters `b a b`
  obtain ⟨x₃, -, hx₃, -, hJx₃', -, -⟩ := kpPair_decomposition hζ H hH hn hA c hc ψ hψ D ε
    (p := 3) (q := 1) (by norm_num) Nat.one_pos hd C hC0
    (fun i : Fin (3 + 1) => LT (![x₀ + s₀, x₀, x₀ + s₀, x₀ + s₀ + s₀] i) ρ) (fun _ => hLirr _)
    (fun _ => hLq _) (MU4) ω hJC'
  obtain ⟨ωx, hJx₃⟩ := hJx₃' (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
    (Nat.mul_pos (show 0 < 3 by norm_num) hd) (BlockShape.uniform 3 d hd))
  have hJx₃' := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 3 d hd).length =>
      LT (![x₀ + s₀, x₀, x₀ + s₀] j) ρ) (by
      funext j
      obtain ⟨_ | _ | _ | k, hk⟩ := j
      · show LT (x₀ + s₀) ρ = LT (x₀ + s₀) ρ
        rfl
      · show LT x₀ ρ = LT x₀ ρ
        rfl
      · show LT (x₀ + s₀) ρ = LT (x₀ + s₀) ρ
        rfl
      · exact absurd hk (by change ¬ k + 1 + 1 + 1 < 3; omega)) hJx₃
  exact kpLine_false_of_word_down hζ H hH hn hA c hc ψ hψ D ε hd ρ hirr hq hexp x₀ x₃ hx₃ _ ωx
    hJx₃'

end KPFamily

end Langlands.KazhdanPatterson
