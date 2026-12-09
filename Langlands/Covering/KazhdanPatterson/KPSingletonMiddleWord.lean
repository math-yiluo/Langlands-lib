import Langlands.Covering.KazhdanPatterson.KPSingletonLineProducts
import Langlands.Covering.KazhdanPatterson.KPTripleProductWords
import Langlands.Covering.KazhdanPatterson.KPTripleProducts
import Langlands.Covering.KazhdanPatterson.KPSegmentCommutation
import Langlands.Covering.KazhdanPatterson.KPProductAssociativityProof
import Langlands.Covering.KazhdanPatterson.KPOneBlockProductProof

/-! # No irreducible representation has the single uniform Jacquet word `ρ, ρν_ρ, ρ` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open CuspidalSupport.LeviAdmissibility (oneBlock)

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

omit [NeZero n] in
/-- On an irreducible representation of the uniform covered Levi carrying the block scalars `zl`,
the scalar word class of `μ` holds exactly when `zl = μ`. -/
theorem kpScalarWordClass_iff_of_hasKPScalarAt {m d : ℕ} (hd : 0 < d)
    (mU : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform m d hd)) (a : Fˣ)
    (W : letI := (D (m * d)).topology; SmoothRep.{0, u, u} ℂ
      (kpStandardLevi ((𝒢) (m * d)) (BlockShape.leviRootSubsetEquiv (m * d)
        (BlockShape.uniform m d hd))))
    (hW : letI := (D (m * d)).topology; W.IsIrreducible) (zl μ : Fin m → ℂ)
    (hsc : ∀ i, HasKPScalarAt hd mU a W i (zl i)) :
    letI := (D (m * d)).topology
    kpScalarWordClass (D := D) hd mU a μ (SmoothRep.irreducibleIsoClass W hW) ↔
      ∀ i, zl i = μ i := by
  let : TopologicalSpace ((𝒢) (m * d)).Extension := (D (m * d)).topology
  have : W.representation.IsIrreducible := hW
  have hne := CuspidalSupport.nontrivial_of_isIrreducible W.representation
  constructor
  · intro hQ i
    exact HasKPScalarAt.eq_of_nontrivial hd mU a (hsc i) (hQ i)
  · intro h i
    rw [← h i]
    exact hsc i

variable {d : ℕ} (hd : 0 < d)

local notation "N4" => ((1 + 2 + 1) * d)
local notation "kW4" => kpWholeLeviEquiv ((𝒢) ((1 + 2 + 1) * d)) (D ((1 + 2 + 1) * d))
local notation "JU4" => kpLeviJacquet ((𝒢) ((1 + 2 + 1) * d)) (D ((1 + 2 + 1) * d)) hn
  (Finset.subset_univ (BlockShape.leviRootSubsetEquiv ((1 + 2 + 1) * d)
    (BlockShape.uniform (1 + 2 + 1) d hd)))

set_option hygiene false in
local notation "lamQ" => fun i : Fin (1 + 2 + 1) =>
  kpLineTwist H hn hA c hc ψ ε D (![s, s + s₀, s, s - s₀] i) ρ
set_option hygiene false in
local notation "zlQ" => fun i : Fin (1 + 2 + 1) => zf (![s, s + s₀, s, s - s₀] i)
set_option hygiene false in
local notation "lamY'" => fun i : Fin (2 + 1 + 1) =>
  kpLineTwist H hn hA c hc ψ ε D (![s + s₀, s, s - s₀, s] i) ρ
set_option hygiene false in
local notation "zlY'" => fun i : Fin (2 + 1 + 1) => zf (![s + s₀, s, s - s₀, s] i)

set_option maxHeartbeats 64000000 in
open Classical in
include hζ hH hψ in
/-- **No irreducible representation with the single word `ρ, ρν_ρ, ρ`.** Let `ρ` be an irreducible
quasicuspidal genuine representation of rank `d` with a central character of norm `|det| ^ (-s)`
such that `ρ ν ^ s` is unitarizable, and let `s₀ > 0` be a reducibility point of `ρ`. No irreducible
genuine representation `T` of rank `3 d` has a uniform Jacquet module that is a metaplectic tensor
product of `(ρ ν ^ s, ρ ν ^ (s + s₀), ρ ν ^ s)`.

Write `b = ρ ν ^ s`, `c = ρ ν ^ (s + s₀)`, `a = ρ ν ^ (s - s₀)`. Such a `T` embeds in a product
`b × y` with `y` of uniform Jacquet word `c b`; the product `y × a` contains the unitarizable socle
`π` of the descending line `(c, b, a)`. In a product `Q` of `(b, y, a)` the word `b c b a` occurs
once; `Q` contains a product `P` of `(T, a)` and a product `Y` of `(b, π)`, which is irreducible.
If `Y` lies in `P`, then `Y ≅ π × b` gives `P` the word `c b a b`, which no shuffle of `(b c b, a)`
carries; otherwise `Y` embeds in `Q / P`, and `P` and `Q / P` both carry the word `b c b a`. -/
theorem kpLine_false_of_middle_word
    (ρ : KPFamilyRep (KK) H c ε D d) (hirr : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D d).topology; IsKPQuasicuspidal ((𝒢) d) (D d) hn ρ.obj.representation)
    (s : ℝ) (χ₀ : Subgroup.center ((𝒢) d).Extension →* ℂˣ)
    (hχ₀ : letI := (D d).topology; ρ.obj.HasCentralCharacter χ₀)
    (hnorm₀ : ∀ z, ‖(χ₀ z : ℂ)‖ = (LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((𝒢) d) z) : F)) ^ (-s))
    (hu : letI := (D d).topology; IsUnitarizable (LT s ρ).obj.representation)
    {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hred : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks d d hd hd)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) hd hd ρ
        (LT s₀ ρ)))
    (eT : Fin (1 + 2) → ℝ) (heT0 : eT 0 = s) (heT1 : eT 1 = s + s₀) (heT2 : eT 2 = s)
    (T : KPFamilyRep (KK) H c ε D ((1 + 2) * d))
    (hT : letI := (D ((1 + 2) * d)).topology; T.obj.IsIrreducible)
    (mT : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform (1 + 2) d hd))
    (ωT : Subgroup.center ((𝒢) ((1 + 2) * d)).Extension →* ℂˣ)
    (hJT : IsGenuineMetaplecticTensorProduct (BlockShape.uniform (1 + 2) d hd) n
      ((𝒢) ((1 + 2) * d)) hn (D ((1 + 2) * d)) ε
      (fun i => (KK) ((BlockShape.uniform (1 + 2) d hd).size i)) H c mT hA
      (fun i => D ((BlockShape.uniform (1 + 2) d hd).size i)) (show 0 < 1 + 2 by omega)
      (fun i => LT (eT i) ρ) ωT
      ((kpNormalizedJacquet ((𝒢) ((1 + 2) * d)) (D ((1 + 2) * d)) hn ε
        (BlockShape.uniform (1 + 2) d hd)).obj T)) :
    False := by
  let : TopologicalSpace ((𝒢) d).Extension := (D d).topology
  let : TopologicalSpace ((𝒢) (1 * d)).Extension := (D (1 * d)).topology
  let : TopologicalSpace ((𝒢) (2 * d)).Extension := (D (2 * d)).topology
  let : TopologicalSpace ((𝒢) ((1 + 2) * d)).Extension := (D ((1 + 2) * d)).topology
  let : TopologicalSpace ((𝒢) ((2 + 1) * d)).Extension := (D ((2 + 1) * d)).topology
  let : TopologicalSpace ((𝒢) ((1 + 2 + 1) * d)).Extension := (D ((1 + 2 + 1) * d)).topology
  let : IsTopologicalGroup ((𝒢) ((1 + 2 + 1) * d)).Extension :=
    (D ((1 + 2 + 1) * d)).isTopologicalGroup
  have hcalc := kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc
    ψ hψ D ε
  have hcomm := kpIrreducibleProductCommutationFor hζ H hH hn hA c hc ψ hψ D ε
  have hLirr : ∀ x : ℝ, letI := (D d).topology; (LT x ρ).obj.IsIrreducible := fun x =>
    (kpRealPowerTwist_isIrreducible_iff (inl ((𝒢) d)) (projection ((𝒢) d))
      (D d).continuous_projection (projection_inl ((𝒢) d)) ε _ ρ).mpr hirr
  have hLq : ∀ x : ℝ, IsKPQuasicuspidal ((𝒢) d) (D d) hn (LT x ρ).obj.representation := fun x =>
    (isKPQuasicuspidal_realPowerTwist_iff ((𝒢) d) (D d) hn _ ρ.obj.representation).mpr hq
  obtain ⟨zf, hzinj, hzf⟩ := exists_kpLine_scalar_injective H hn hA c hc ψ D ε hd ρ hirr
  -- `T` embeds in a product `x × y`
  obtain ⟨x', y', hx', hy', hJx', hJy', ω₁, P₁, hP₁, hTP₁⟩ := kpPair_decomposition hζ H hH hn hA
    c hc ψ hψ D ε (p := 1) (q := 2) Nat.one_pos Nat.two_pos hd T hT (fun i => LT (eT i) ρ)
    (fun _ => hLirr _) (fun _ => hLq _) mT ωT hJT
  -- the first factor is weakly equivalent to `b`
  have hb₁ := rankCastRep_isIrreducible (KK) H c ε D (Nat.one_mul d).symm _ (hLirr s)
  have ha₁ := rankCastRep_isIrreducible (KK) H c ε D (Nat.one_mul d).symm _ (hLirr (s - s₀))
  obtain ⟨ωx, hJx⟩ := hJx' (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
    (Nat.mul_pos Nat.one_pos hd) (BlockShape.uniform 1 d hd))
  have hJx2 := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun _ : Fin (BlockShape.uniform 1 d hd).length => LT s ρ) (by
      funext j
      obtain ⟨_ | k, hk⟩ := j
      · show LT (eT 0) ρ = LT s ρ
        rw [heT0]
      · exact absurd hk (by change ¬ k + 1 < 1; omega)) hJx
  have hw := isKPWeaklyEquivalent_rankCastRep_of_uniformOne hζ H hH hn hA c hc ψ hψ D ε hd
    (LT s ρ) (hLirr s) x' hx' _ ωx hJx2
  have hP₁' : IsKPInducedProduct hn hA (KK) H c D ε
      (kpPairCoarseShape (p := 1) (q := 2) Nat.one_pos Nat.two_pos hd) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos Nat.two_pos hd) (kpPair_rank_sum 1 2 d)
        (RC (LT s ρ)) y') ω₁ P₁ := by
    obtain ⟨m, τ, hτ, e⟩ := hP₁
    refine ⟨m, τ, IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences _ n _ hn
      (D ((1 + 2) * d)) ε _ H c m hA _ Nat.zero_lt_two ?_ hτ, e⟩
    intro i
    fin_cases i
    · exact hw
    · exact (isKPWeaklyEquivalent_equivalence _ _ _ _ _ _ _).refl y'
  -- the second factor has the word `c b`
  obtain ⟨ωy, hJy⟩ := hJy' (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
    (Nat.mul_pos Nat.two_pos hd) (BlockShape.uniform 2 d hd))
  have hJy2 := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 2 d hd).length => LT (![s + s₀, s] j) ρ) (by
      funext j
      obtain ⟨_ | _ | k, hk⟩ := j
      · show LT (eT 1) ρ = LT (s + s₀) ρ
        rw [heT1]
      · show LT (eT 2) ρ = LT s ρ
        rw [heT2]
      · exact absurd hk (by change ¬ k + 1 + 1 < 2; omega)) hJy
  -- the descending socle `π` in `y × a`
  obtain ⟨ω₂, I₂, hI₂⟩ := hcalc.exists_character_pair (Nat.mul_pos Nat.two_pos hd)
    (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 2 1 d) hy' ha₁
  obtain ⟨π, hπirr, hπadm, hπunit, hπI₂, ωπ, hJπ⟩ := exists_kpLine_descending_socle hζ H hH hn hA
    c hc ψ hψ D ε hd ρ hirr hq s χ₀ hχ₀ hnorm₀ hs₀ hred y' hy' _ ωy hJy2 ω₂ I₂ hI₂
  -- products at a common central character
  obtain ⟨-, hsc₁⟩ := hcalc.pair_scalar (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos Nat.two_pos hd)
    (kpPair_rank_sum 1 2 d) hb₁ hy' hP₁'
  have hvT := fun z => IsKPInducedProduct.kpScalarPowerValue_of_isSubrepresentation hP₁' hT hTP₁ z
  obtain ⟨ω, P, hP⟩ := hcalc.exists_character_pair (Nat.mul_pos (show 0 < 1 + 2 by omega) hd)
    (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum (1 + 2) 1 d) hT ha₁
  obtain ⟨hgen, hsc⟩ := hcalc.pair_scalar (Nat.mul_pos (show 0 < 1 + 2 by omega) hd)
    (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum (1 + 2) 1 d) hT ha₁ hP
  obtain ⟨Q, hQ⟩ := hcalc.exists_triple (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos Nat.two_pos hd)
    (Nat.mul_pos Nat.one_pos hd) (kpTriple_rank_sum 1 2 1 d) hb₁ hy' ha₁ hgen
    (fun z => (hsc z).trans (by rw [hvT z, hsc₁ z]))
  obtain ⟨-, hsc₂⟩ := hcalc.pair_scalar (Nat.mul_pos Nat.two_pos hd) (Nat.mul_pos Nat.one_pos hd)
    (kpPair_rank_sum 2 1 d) hy' ha₁ hI₂
  have hvπ := fun z => IsKPInducedProduct.kpScalarPowerValue_of_isSubrepresentation hI₂ hπirr
    hπI₂ z
  obtain ⟨Y, hY⟩ := hcalc.exists_pair (Nat.mul_pos Nat.one_pos hd)
    (Nat.mul_pos (show 0 < 2 + 1 by omega) hd) (kpPair_rank_sum 1 (2 + 1) d) hb₁ hπirr hgen
    (fun z => (hsc z).trans (by rw [hvT z, hsc₁ z, hvπ z, hsc₂ z, mul_assoc]))
  obtain ⟨Y', hY'⟩ := hcalc.exists_pair_swap (Nat.mul_pos Nat.one_pos hd)
    (Nat.mul_pos (show 0 < 2 + 1 by omega) hd) (kpPair_rank_sum 1 (2 + 1) d)
    (kpPair_rank_sum (2 + 1) 1 d) hb₁ hπirr hY
  -- `P` and `Y` lie in `Q`
  obtain ⟨ω₃, ha₁s⟩ := hcalc.exists_oneBlock_self (Nat.mul_pos Nat.one_pos hd) ha₁
  obtain ⟨ω₀, hb₁s⟩ := hcalc.exists_oneBlock_self (Nat.mul_pos Nat.one_pos hd) hb₁
  have hPQ := (hcalc.assoc.leftTriple (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos Nat.two_pos hd)
    (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 1 2 d) (kpPair_rank_sum (1 + 2) 1 d) hb₁ hy' ha₁
    hT hP₁' ha₁s hP hQ).1 hTP₁
  have hYQ := (hcalc.assoc.rightTriple (Nat.mul_pos Nat.one_pos hd) (Nat.mul_pos Nat.two_pos hd)
    (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 2 1 d) (kpPair_rank_sum 1 (2 + 1) d) hb₁ hy'
    ha₁ hπirr hb₁s hI₂ hY hQ).1 hπI₂
  -- `Y` is irreducible, and isomorphic to `Y'`
  have hYirr := kpLine_unitary_pair_isIrreducible hζ H hH hn hA c hc ψ hψ D ε hd ρ hirr hq s hu
    hs₀ π hπirr hπadm hπunit ωπ hJπ ω Y hY
  obtain ⟨eYY'⟩ := hcomm.pair (Nat.mul_pos Nat.one_pos hd)
    (Nat.mul_pos (show 0 < 2 + 1 by omega) hd) (kpPair_rank_sum 1 (2 + 1) d)
    (kpPair_rank_sum (2 + 1) 1 d) hb₁ hπirr hY hY' hYirr
  have hY'irr : Y'.obj.IsIrreducible :=
    SmoothRep.isIrreducible_of_iso ((ObjectProperty.ι _).mapIso eYY') hYirr
  -- the uniform Jacquet modules of the letters
  obtain ⟨ωb, hJb⟩ := rankCastRep_uniformOne_tensor hζ H hH hn hA c hc ψ hψ D ε hd
    (LT s ρ) (hLirr s)
  obtain ⟨ωa, hJa⟩ := rankCastRep_uniformOne_tensor hζ H hH hn hA c hc ψ hψ D ε hd
    (LT (s - s₀) ρ) (hLirr (s - s₀))
  have hJbQ := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 1 d hd).length =>
      (lamQ) ⟨j, by have := j.isLt; change (j : ℕ) < 1 at this; omega⟩) (by
      funext j
      obtain ⟨_ | k, hk⟩ := j
      · rfl
      · exact absurd hk (by change ¬ k + 1 < 1; omega)) hJb
  have hJyQ := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 2 d hd).length =>
      (lamQ) ⟨1 + j, by have := j.isLt; change (j : ℕ) < 2 at this; omega⟩) (by
      funext j
      obtain ⟨_ | _ | k, hk⟩ := j
      · rfl
      · rfl
      · exact absurd hk (by change ¬ k + 1 + 1 < 2; omega)) hJy2
  have hJaQ := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 1 d hd).length =>
      (lamQ) ⟨1 + 2 + j, by have := j.isLt; change (j : ℕ) < 1 at this; omega⟩) (by
      funext j
      obtain ⟨_ | k, hk⟩ := j
      · rfl
      · exact absurd hk (by change ¬ k + 1 < 1; omega)) hJa
  have hJTP := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform (1 + 2) d hd).length =>
      (lamQ) ⟨j, by have := j.isLt; change (j : ℕ) < 1 + 2 at this; omega⟩) (by
      funext j
      obtain ⟨_ | _ | _ | k, hk⟩ := j
      · show LT (eT 0) ρ = LT s ρ
        rw [heT0]
      · show LT (eT 1) ρ = LT (s + s₀) ρ
        rw [heT1]
      · show LT (eT 2) ρ = LT s ρ
        rw [heT2]
      · exact absurd hk (by change ¬ k + 1 + 1 + 1 < 1 + 2; omega)) hJT
  have hJπY := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform (2 + 1) d hd).length =>
      (lamQ) ⟨1 + j, by have := j.isLt; change (j : ℕ) < 2 + 1 at this; omega⟩) (by
      funext j
      obtain ⟨_ | _ | _ | k, hk⟩ := j
      · rfl
      · rfl
      · rfl
      · exact absurd hk (by change ¬ k + 1 + 1 + 1 < 2 + 1; omega)) hJπ
  have hJπY' := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform (2 + 1) d hd).length =>
      (lamY') ⟨j, by have := j.isLt; change (j : ℕ) < 2 + 1 at this; omega⟩) (by
      funext j
      obtain ⟨_ | _ | _ | k, hk⟩ := j
      · rfl
      · rfl
      · rfl
      · exact absurd hk (by change ¬ k + 1 + 1 + 1 < 2 + 1; omega)) hJπ
  have hJbY' := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 1 d hd).length =>
      (lamY') ⟨2 + 1 + j, by have := j.isLt; change (j : ℕ) < 1 at this; omega⟩) (by
      funext j
      obtain ⟨_ | k, hk⟩ := j
      · rfl
      · exact absurd hk (by change ¬ k + 1 < 1; omega)) hJb
  -- the words of `Q`, `P`, `Y` and `Y'`
  let mU4 := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ
    (Nat.mul_pos (show 0 < 1 + 2 + 1 by omega) hd) (BlockShape.uniform (1 + 2 + 1) d hd)
  obtain ⟨hfinQ, WQ, hWQ, hWscQ, hcountQ, -⟩ := kpTripleProduct_words hζ H hH hn hA c hc ψ hψ D ε
    (p := 1) (q := 2) (r := 1) Nat.one_pos Nat.two_pos Nat.one_pos hd
    kpMetaplecticTensorJacquetLength (lamQ) (fun _ => hLq _) _ y' _ hb₁ hy' ha₁ _ ωb hJbQ _ ωy
    hJyQ _ ωa hJaQ mU4 (ϖ) (zlQ) (fun i => hzf _) ω Q hQ
  obtain ⟨-, -, -, -, -, -, hfinP, WP, hWP, hWscP, -, hcountP, hPCLP⟩ := kpPairProduct_words hζ H
    hH hn hA c hc ψ hψ D ε (p := 1 + 2) (q := 1) (by norm_num) Nat.one_pos hd
    kpMetaplecticTensorJacquetLength (lamQ) (fun _ => hLq _) T _ hT ha₁ mT ωT hJTP _ ωa hJaQ mU4
    (ϖ) (zlQ) (fun i => hzf _) ω P hP
  obtain ⟨-, -, -, -, -, -, hfinY, -, -, -, -, -, hPCLY⟩ := kpPairProduct_words hζ H hH hn hA c hc
    ψ hψ D ε (p := 1) (q := 2 + 1) Nat.one_pos (by norm_num) hd
    kpMetaplecticTensorJacquetLength (lamQ) (fun _ => hLq _) _ π hb₁ hπirr _ ωb hJbQ _ ωπ hJπY
    mU4 (ϖ) (zlQ) (fun i => hzf _) ω Y hY
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hPCLY'⟩ := kpPairProduct_words hζ H hH hn hA c hc
    ψ hψ D ε (p := 2 + 1) (q := 1) (by norm_num) Nat.one_pos hd
    kpMetaplecticTensorJacquetLength (lamY') (fun _ => hLq _) π _ hπirr hb₁ _ ωπ hJπY' _ ωb hJbY'
    mU4 (ϖ) (zlY') (fun i => hzf _) ω Y' hY'
  have hk4 : ∀ k : Fin (1 + 2 + 1), k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hperm : ∀ e : Equiv.Perm (Fin (1 + 2 + 1)), e 1 = 1 → e 3 = 3 → e.symm 1 < e.symm 2 →
      e = 1 := by decide
  have hperm0 : ∀ e : Equiv.Perm (Fin (1 + 2 + 1)), e.symm 0 < e.symm 1 → e 0 ≠ 1 := by decide
  -- the word `b c b a` occurs at most once in `Q`
  have hQ1 : SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU4 (ϖ) (zlQ))
      ⟨_, hfinQ⟩ ≤ 1 := by
    refine (hcountQ _).trans ?_
    have hsub : Finset.univ.filter (fun e : Equiv.Perm (Fin (1 + 2 + 1)) =>
        IsKPUniformBlockShuffle hd (BlockShape.leviRootSubsetEquiv ((1 + 2 + 1) * d)
          (kpTripleCoarseShape Nat.one_pos Nat.two_pos Nat.one_pos hd)) e.symm ∧
          (kpScalarWordClass (D := D) hd mU4 (ϖ) (zlQ))
            (SmoothRep.irreducibleIsoClass (WQ e) (hWQ e))) ⊆ {1} := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨hsh, hcl⟩ := he
      have hz := (kpScalarWordClass_iff_of_hasKPScalarAt H hn hA c hc ψ D hd mU4 (ϖ) (WQ e)
        (hWQ e) (fun i => (zlQ) (e i)) (zlQ) (hWscQ e)).mp hcl
      have h12 := IsKPUniformBlockShuffle.triple_lt Nat.one_pos Nat.two_pos Nat.one_pos hd hsh
        (i := 1) (j := 2) (by decide) (Or.inr (Or.inl ⟨by decide, by decide⟩))
      have he1 : e 1 = 1 := by
        have h := hzinj (hz 1)
        rcases hk4 (e 1) with h' | h' | h' | h' <;> rw [h'] at h
        · change s = s + s₀ at h
          linarith
        · exact h'
        · change s = s + s₀ at h
          linarith
        · change s - s₀ = s + s₀ at h
          linarith
      have he3 : e 3 = 3 := by
        have h := hzinj (hz 3)
        rcases hk4 (e 3) with h' | h' | h' | h' <;> rw [h'] at h
        · change s = s - s₀ at h
          linarith
        · change s + s₀ = s - s₀ at h
          linarith
        · change s = s - s₀ at h
          linarith
        · exact h'
      rw [Finset.mem_singleton]
      exact hperm e he1 he3 h12
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  -- no shuffle of `(b c b, a)` carries the word `c b a b`
  have hP0 : SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU4 (ϖ) (zlY'))
      ⟨_, hfinP⟩ ≤ 0 := by
    refine (hcountP _).trans (le_of_eq ?_)
    norm_cast
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨hsh, hcl⟩ := he
    have hz := (kpScalarWordClass_iff_of_hasKPScalarAt H hn hA c hc ψ D hd mU4 (ϖ) (WP e)
      (hWP e) (fun i => (zlQ) (e i)) (zlY') (hWscP e)).mp hcl
    have h01 := IsKPUniformBlockShuffle.pair_lt (show 0 < 1 + 2 by omega) Nat.one_pos hd hsh
      (i := 0) (j := 1) (by decide) (Or.inl (by decide))
    have hne := hperm0 e h01
    have h := hzinj (hz 0)
    rcases hk4 (e 0) with h' | h' | h' | h' <;> rw [h'] at h
    · change s = s + s₀ at h
      linarith
    · exact hne h'
    · change s = s + s₀ at h
      linarith
    · change s - s₀ = s + s₀ at h
      linarith
  -- the word `b c b a` occurs in `Y`, and `c b a b` in `Y'`
  obtain ⟨hfinY1, hY1⟩ := hPCLY Y hYirr (𝟙 _) (fun _ _ h => h)
  obtain ⟨hfinY'1, hY'1⟩ := hPCLY' Y' hY'irr (𝟙 _) (fun _ _ h => h)
  have hYY' : SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU4 (ϖ) (zlY'))
      ⟨_, hfinY1⟩ = SmoothRep.ClassCount.count (kpScalarWordClass (D := D) hd mU4 (ϖ) (zlY'))
      ⟨_, hfinY'1⟩ :=
    SmoothRep.ClassCount.count_eq_of_iso _ ⟨_, hfinY1⟩ ⟨_, hfinY'1⟩
      ((JU4).mapIso ((SmoothRep.pullbackFunctor (kW4)).mapIso ((ObjectProperty.ι _).mapIso eYY')))
  -- the quotient `Q / P`
  obtain ⟨jY, hjY⟩ := hYQ
  obtain ⟨jP, hjP⟩ := hPQ
  have hE := Derivative.LevelCalculus.isShortExact_mkQ jP hjP
  by_cases hf : ∀ v, SmoothRep.hom (SmoothRep.mkQ Q.obj (SmoothRep.hom jP).range)
      (SmoothRep.hom jY v) = 0
  · -- `Y` lies in `P`
    obtain ⟨g, -, hginj⟩ := SmoothRep.exists_factor_of_range_le jY jP hjP (fun v => by
      have hv : SmoothRep.hom jY v ∈ LinearMap.ker (SmoothRep.hom (SmoothRep.mkQ Q.obj
          (SmoothRep.hom jP).range)).toLinearMap := hf v
      rw [← hE.exact] at hv
      exact LinearMap.mem_range.mp hv)
    have hJg := ExactSmoothTransport.map_injective _
      (kpLeviJacquet_isExact ((𝒢) ((1 + 2 + 1) * d)) (D ((1 + 2 + 1) * d)) hn
        (Finset.subset_univ (BlockShape.leviRootSubsetEquiv ((1 + 2 + 1) * d)
          (BlockShape.uniform (1 + 2 + 1) d hd))))
      ((SmoothRep.pullbackFunctor (kW4)).map g) (hginj hjY)
    have hle := SmoothRep.ClassCount.count_le_of_injective
      (kpScalarWordClass (D := D) hd mU4 (ϖ) (zlY')) ⟨_, hfinY1⟩ ⟨_, hfinP⟩ _ hJg
    omega
  · -- `Y` embeds in `Q / P`
    push Not at hf
    obtain ⟨v₀, hv₀⟩ := hf
    have : Y.obj.representation.IsIrreducible := hYirr
    have hfinj : Function.Injective (SmoothRep.hom (jY ≫ SmoothRep.mkQ Q.obj
        (SmoothRep.hom jP).range)) := by
      refine (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right ?_
      intro h0
      apply hv₀
      change SmoothRep.hom (jY ≫ SmoothRep.mkQ Q.obj (SmoothRep.hom jP).range) v₀ = 0
      rw [h0]
      rfl
    have hE' := Derivative.LevelCalculus.isShortExact_map
      (kpLeviJacquet_isExact ((𝒢) ((1 + 2 + 1) * d)) (D ((1 + 2 + 1) * d)) hn
        (Finset.subset_univ (BlockShape.leviRootSubsetEquiv ((1 + 2 + 1) * d)
          (BlockShape.uniform (1 + 2 + 1) d hd))))
      (show Derivative.LevelCalculus.IsShortExact ((SmoothRep.pullbackFunctor (kW4)).map jP)
        ((SmoothRep.pullbackFunctor (kW4)).map (SmoothRep.mkQ Q.obj (SmoothRep.hom jP).range)) from
        ⟨hE.injective, hE.surjective, hE.exact⟩)
    have hfinq : ((JU4).obj (SmoothRep.pullback (kW4)
        (SmoothRep.quotient Q.obj (SmoothRep.hom jP).range))).HasFiniteLength :=
      IsFiniteLength.of_surjective (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (SmoothRep.hom ((JU4).map ((SmoothRep.pullbackFunctor (kW4)).map
          (SmoothRep.mkQ Q.obj (SmoothRep.hom jP).range))))) hfinQ hE'.surjective
    have hsplit := SmoothRep.ClassCount.count_shortExact
      (kpScalarWordClass (D := D) hd mU4 (ϖ) (zlQ)) ⟨_, hfinP⟩ ⟨_, hfinQ⟩ ⟨_, hfinq⟩ _ _
      ⟨hE'.injective, hE'.surjective, hE'.exact⟩
    have hJf := ExactSmoothTransport.map_injective _
      (kpLeviJacquet_isExact ((𝒢) ((1 + 2 + 1) * d)) (D ((1 + 2 + 1) * d)) hn
        (Finset.subset_univ (BlockShape.leviRootSubsetEquiv ((1 + 2 + 1) * d)
          (BlockShape.uniform (1 + 2 + 1) d hd))))
      ((SmoothRep.pullbackFunctor (kW4)).map (jY ≫ SmoothRep.mkQ Q.obj (SmoothRep.hom jP).range))
      hfinj
    have hq1 := SmoothRep.ClassCount.count_le_of_injective
      (kpScalarWordClass (D := D) hd mU4 (ϖ) (zlQ)) ⟨_, hfinY1⟩ ⟨_, hfinq⟩ _ hJf
    -- `P` carries the word `b c b a`
    have hPfin := hP.hasFiniteLength
    have : Nontrivial P.obj := hP.nontrivial (Nat.mul_pos (show 0 < 1 + 2 + 1 by omega) hd)
    obtain ⟨V0, hV0, jV, hjV⟩ :=
      Classification.SegmentHeadSupport.exists_irreducible_subrepresentation hPfin
    let V : KPFamilyRep (KK) H c ε D ((1 + 2 + 1) * d) :=
      ⟨V0, GenuineSmoothRep.property_of_injective _ ε jV hjV P.property⟩
    obtain ⟨hfinV, hV1⟩ := hPCLP V hV0 jV hjV
    have hJV := ExactSmoothTransport.map_injective _
      (kpLeviJacquet_isExact ((𝒢) ((1 + 2 + 1) * d)) (D ((1 + 2 + 1) * d)) hn
        (Finset.subset_univ (BlockShape.leviRootSubsetEquiv ((1 + 2 + 1) * d)
          (BlockShape.uniform (1 + 2 + 1) d hd))))
      ((SmoothRep.pullbackFunctor (kW4)).map jV) hjV
    have hp1 := SmoothRep.ClassCount.count_le_of_injective
      (kpScalarWordClass (D := D) hd mU4 (ϖ) (zlQ)) ⟨_, hfinV⟩ ⟨_, hfinP⟩ _ hJV
    omega

end KPFamily

end Langlands.KazhdanPatterson
