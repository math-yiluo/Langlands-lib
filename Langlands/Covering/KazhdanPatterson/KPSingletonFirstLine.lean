import Langlands.Covering.KazhdanPatterson.KPSingletonMiddleWord
import Langlands.Covering.KazhdanPatterson.KPSingletonFirstProduct
import Langlands.Covering.KazhdanPatterson.KPSegmentCasselmanReduction
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist
import Langlands.Covering.KazhdanPatterson.KPRealPowerTwistComparisons
import Langlands.Covering.KazhdanPatterson.KPRealTwistTransport
import Langlands.Covering.KazhdanPatterson.KPTwoBlocksUniformTransport
import Langlands.Covering.KazhdanPatterson.KPCuspidalSquareIrreducibilityProof

/-! # The product `Z([0, 1]_{ρν^x}) × ρν^x` on a cuspidal line is irreducible

Here `ν_ρ = ν ^ s₀` for the reducibility exponent `s₀` of `ρ`, so `Z([0, 1]_{ρν^x})` has the
ascending uniform Jacquet word `(ρν^x, ρν^{x+s₀})`. -/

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

variable {d : ℕ} (hd : 0 < d)

set_option maxHeartbeats 4000000 in
omit [NeZero n] in
/-- A real twist `T ν ^ t` of a representation whose uniform Jacquet module is a metaplectic
tensor product of `lam` has uniform Jacquet module a metaplectic tensor product of the twisted
family `lam ν ^ t`. -/
theorem kpLineTwist_jacquet_tensor {k : ℕ} (hk : 0 < k) (T : KPFamilyRep (KK) H c ε D (k * d))
    (lam : Fin k → KPFamilyRep (KK) H c ε D d)
    (m : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform k d hd))
    (ω : Subgroup.center ((𝒢) (k * d)).Extension →* ℂˣ)
    (X : KPGenuineLeviSmoothRep.{u, u} ((𝒢) (k * d)) (D (k * d)).topology ε
      (BlockShape.uniform k d hd))
    (hX : IsGenuineMetaplecticTensorProduct (BlockShape.uniform k d hd) n ((𝒢) (k * d)) hn
      (D (k * d)) ε (fun i => (KK) ((BlockShape.uniform k d hd).size i)) H c m hA
      (fun i => D ((BlockShape.uniform k d hd).size i)) hk (fun i => lam i) ω X)
    (e : (kpNormalizedJacquet ((𝒢) (k * d)) (D (k * d)) hn ε (BlockShape.uniform k d hd)).obj T ≅
      X) (t : ℝ) :
    ∃ ω' : Subgroup.center ((𝒢) (k * d)).Extension →* ℂˣ,
      IsGenuineMetaplecticTensorProduct (BlockShape.uniform k d hd) n ((𝒢) (k * d)) hn
        (D (k * d)) ε (fun i => (KK) ((BlockShape.uniform k d hd).size i)) H c m hA
        (fun i => D ((BlockShape.uniform k d hd).size i)) hk (fun i => LT t (lam i)) ω'
        ((kpNormalizedJacquet ((𝒢) (k * d)) (D (k * d)) hn ε (BlockShape.uniform k d hd)).obj
          (LT t T)) := by
  let : TopologicalSpace ((𝒢) (k * d)).Extension := (D (k * d)).topology
  have hX' := IsGenuineMetaplecticTensorProduct.blockRealPowerTwist (BlockShape.uniform k d hd)
    ((𝒢) (k * d)) (D (k * d)) ε n hn (fun i => (KK) ((BlockShape.uniform k d hd).size i)) H c m hA
    (fun i => D ((BlockShape.uniform k d hd).size i)) hk (fun i => lam i) (fun _ => t) ω X hX
  have hrep : ((coveredLeviBlockRealPowerTwist (BlockShape.uniform k d hd) ((𝒢) (k * d))
      (D (k * d)) ε (fun _ => t)).obj ((kpNormalizedJacquet ((𝒢) (k * d)) (D (k * d)) hn ε
        (BlockShape.uniform k d hd)).obj T)).obj.representation =
      Langlands.twist ((kpRealPowerCharacter (projection ((𝒢) (k * d))) t).comp
        (leviPreimage (BlockShape.uniform k d hd) ((𝒢) (k * d))).subtype)
        ((kpNormalizedJacquet ((𝒢) (k * d)) (D (k * d)) hn ε
          (BlockShape.uniform k d hd)).obj T).obj.representation :=
    congrArg (fun η => Langlands.twist η ((kpNormalizedJacquet ((𝒢) (k * d)) (D (k * d)) hn ε
      (BlockShape.uniform k d hd)).obj T).obj.representation)
      (coveredLeviBlockRealPowerCharacter_const (BlockShape.uniform k d hd) ((𝒢) (k * d)) t)
  let E := (equivOfRepresentationEq hrep).trans
    (kpNormalizedJacquet_realPowerTwistEquiv ((𝒢) (k * d)) (D (k * d)) hn ε
      (BlockShape.uniform k d hd) T t).symm
  exact ⟨_, IsGenuineMetaplecticTensorProduct.of_iso (BlockShape.uniform k d hd) n
    ((𝒢) (k * d)) hn (D (k * d)) ε (fun i => (KK) ((BlockShape.uniform k d hd).size i)) H c m hA
    (fun i => D ((BlockShape.uniform k d hd).size i)) hk
    (((coveredLeviBlockRealPowerTwist (BlockShape.uniform k d hd) ((𝒢) (k * d)) (D (k * d)) ε
      (fun _ => t)).mapIso e).symm ≪≫ ObjectProperty.isoMk _ (SmoothRep.mkIso E)) hX'⟩

include hζ hH hψ in
/-- Every product of an irreducible quasicuspidal `π` with itself, along the uniform shape with two
blocks, is irreducible (Kaplan, Lapid and Zou, Proposition 6.10). -/
theorem kpCuspidal_uniformSquare_isIrreducible (π : KPFamilyRep (KK) H c ε D d)
    (hπ : letI := (D d).topology; π.obj.IsIrreducible)
    (hq : letI := (D d).topology; IsKPQuasicuspidal ((𝒢) d) (D d) hn π.obj.representation)
    (ω' : Subgroup.center ((𝒢) (2 * d)).Extension →* ℂˣ) (P' : KPFamilyRep (KK) H c ε D (2 * d))
    (hP' : IsKPInducedProduct hn hA (KK) H c D ε (BlockShape.uniform 2 d hd) Nat.zero_lt_two
      (fun j => ![π, π] j) ω' P') :
    letI := (D (2 * d)).topology; P'.obj.IsIrreducible := by
  let := (D (2 * d)).topology
  by_contra hred
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP'
  have hex : HasReducibleTensorInduction (KK) hn H c ε D hA (BlockShape.uniform 2 d hd)
      Nat.zero_lt_two (fun j => ![π, π] j) :=
    ⟨m, ω', τ, hτ, fun hirr => hred (SmoothRep.isIrreducible_of_iso
      ((ObjectProperty.ι _).mapIso e) hirr)⟩
  obtain ⟨m', ω'', τ', hτ', hred'⟩ := HasReducibleTensorInduction.of_heq (KK) hn H c ε D hA
    (by ring) (heq_twoBlocks_uniformTwo d hd).symm Nat.zero_lt_two Nat.zero_lt_two
    (heq_twoBlocksFamily_uniformTwo (KK) H c ε D hd π π _ rfl rfl).symm hex
  exact hred' (kpCuspidalSquareIrreducibility F n hζ hn hA H hH c hc ψ hψ D ε d hd π hπ hq m' ω''
    τ' hτ')

include hζ hH hψ in
/-- A reducibility exponent `s₀` of `ρ` gives a metaplectic tensor product of `(ρ, ρ ν ^ s₀)` with
reducible normalized induction. -/
theorem hasReducibleTensorInduction_of_isKPReducibilityExponent (ρ : KPFamilyRep (KK) H c ε D d)
    (hirr : letI := (D d).topology; ρ.obj.IsIrreducible) {s₀ : ℝ}
    (hexp : IsKPReducibilityExponent hn hA (KK) H c D ε hd ρ s₀) :
    HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks d d hd hd) Nat.zero_lt_two
      (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) hd hd ρ (LT s₀ ρ)) := by
  let : TopologicalSpace ((𝒢) d).Extension := (D d).topology
  have hL : (LT s₀ ρ).obj.IsIrreducible :=
    (kpRealPowerTwist_isIrreducible_iff (inl ((𝒢) d)) (projection ((𝒢) d))
      (D d).continuous_projection (projection_inl ((𝒢) d)) ε _ ρ).mpr hirr
  obtain ⟨ω, τ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct_some_centralCharacter
    (Shahidi.twoBlocks d d hd hd) n ((𝒢) (d + d)) hn (D (d + d)) ε
    (fun i => (KK) ((Shahidi.twoBlocks d d hd hd).size i)) H c
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (by omega) (Shahidi.twoBlocks d d hd hd))
    hA (fun i => D ((Shahidi.twoBlocks d d hd hd).size i)) Nat.zero_lt_two
    (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) hd hd ρ (LT s₀ ρ))
    (by intro i; fin_cases i; exacts [hirr, hL]) (by omega) (kpHilbertPairing_skew hζ H hH)
    (kpHilbertPairing_radical hζ H hH) (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ (d + d))
    (fun i => kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ _)
  exact ⟨_, ω, τ, hτ, (hexp.2 _ s₀ ω τ hτ).mpr (Or.inl rfl)⟩

set_option maxHeartbeats 16000000 in
include hζ hH hψ in
/-- **Irreducibility of `Z([0, 1]_{ρν^x}) × ρν^x`** (Lapid and Mínguez, Lemma A.6, for `Z`). Let
`ρ` be an irreducible quasicuspidal genuine representation of rank `d` with reducibility exponent
`s₀`, let `Z₁` be irreducible of rank `2 d` whose uniform Jacquet module is a metaplectic tensor
product of the ascending word `(ρ ν ^ x, ρ ν ^ (x + s₀))` (as for `Z([0, 1]_{ρν^x})` with
`ν_ρ = ν ^ s₀`), and let `Z₂` be irreducible of rank `d` whose uniform Jacquet module is a
metaplectic tensor product of `(ρ ν ^ x)`. Every product of `(Z₁, Z₂)` is irreducible. -/
theorem kpLine_first_isIrreducible (ρ : KPFamilyRep (KK) H c ε D d)
    (hirr : letI := (D d).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D d).topology; IsKPQuasicuspidal ((𝒢) d) (D d) hn ρ.obj.representation)
    {s₀ : ℝ} (hexp : IsKPReducibilityExponent hn hA (KK) H c D ε hd ρ s₀) (x₀ : ℝ)
    (Z₁ : KPFamilyRep (KK) H c ε D (2 * d)) (hZ₁ : letI := (D (2 * d)).topology; Z₁.obj.IsIrreducible)
    (m₁ : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform 2 d hd))
    (ω₁ : Subgroup.center ((𝒢) (2 * d)).Extension →* ℂˣ)
    (hJ₁ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 2 d hd) n ((𝒢) (2 * d)) hn
      (D (2 * d)) ε (fun i => (KK) ((BlockShape.uniform 2 d hd).size i)) H c m₁ hA
      (fun i => D ((BlockShape.uniform 2 d hd).size i)) Nat.two_pos
      (fun j => LT (![x₀, x₀ + s₀] j) ρ) ω₁
      ((kpNormalizedJacquet ((𝒢) (2 * d)) (D (2 * d)) hn ε (BlockShape.uniform 2 d hd)).obj Z₁))
    (Z₂ : KPFamilyRep (KK) H c ε D (1 * d)) (hZ₂ : letI := (D (1 * d)).topology; Z₂.obj.IsIrreducible)
    (m₂ : KPShapeComparison (K := KK) (H := H) (c := c) (BlockShape.uniform 1 d hd))
    (ω₂ : Subgroup.center ((𝒢) (1 * d)).Extension →* ℂˣ)
    (hJ₂ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform 1 d hd) n ((𝒢) (1 * d)) hn
      (D (1 * d)) ε (fun i => (KK) ((BlockShape.uniform 1 d hd).size i)) H c m₂ hA
      (fun i => D ((BlockShape.uniform 1 d hd).size i)) Nat.one_pos (fun _ => LT x₀ ρ) ω₂
      ((kpNormalizedJacquet ((𝒢) (1 * d)) (D (1 * d)) hn ε (BlockShape.uniform 1 d hd)).obj Z₂))
    (ω : Subgroup.center ((𝒢) ((2 + 1) * d)).Extension →* ℂˣ)
    (P : KPFamilyRep (KK) H c ε D ((2 + 1) * d))
    (hP : IsKPInducedProduct hn hA (KK) H c D ε
      (kpPairCoarseShape (p := 2) (q := 1) Nat.two_pos Nat.one_pos hd) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPFamilyRep (KK) H c ε D s)
        (Nat.mul_pos Nat.two_pos hd) (Nat.mul_pos Nat.one_pos hd) (kpPair_rank_sum 2 1 d) Z₁ Z₂)
      ω P) :
    letI := (D ((2 + 1) * d)).topology; P.obj.IsIrreducible := by
  let : TopologicalSpace ((𝒢) d).Extension := (D d).topology
  let : TopologicalSpace ((𝒢) ((2 + 1) * d)).Extension := (D ((2 + 1) * d)).topology
  have hLirr : ∀ x : ℝ, letI := (D d).topology; (LT x ρ).obj.IsIrreducible := fun x =>
    (kpRealPowerTwist_isIrreducible_iff (inl ((𝒢) d)) (projection ((𝒢) d))
      (D d).continuous_projection (projection_inl ((𝒢) d)) ε _ ρ).mpr hirr
  have hLq : ∀ x : ℝ, IsKPQuasicuspidal ((𝒢) d) (D d) hn (LT x ρ).obj.representation := fun x =>
    (isKPQuasicuspidal_realPowerTwist_iff ((𝒢) d) (D d) hn _ ρ.obj.representation).mpr hq
  obtain ⟨zf, hzinj, hzf⟩ := exists_kpLine_scalar_injective H hn hA c hc ψ D ε hd ρ hirr
  have hs₀ := hexp.1
  have hJx := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 2 d hd).length =>
      (fun i : Fin (2 + 1) => LT (![x₀, x₀ + s₀, x₀] i) ρ)
        ⟨j, by have := j.isLt; change (j : ℕ) < 2 at this; omega⟩) (by
      funext j
      obtain ⟨_ | _ | k, hk⟩ := j
      · rfl
      · rfl
      · exact absurd hk (by change ¬ k + 1 + 1 < 2; omega)) hJ₁
  have hJy := IsGenuineMetaplecticTensorProduct.congr_family_kp H hn hA c hc ψ D ε
    (fam' := fun j : Fin (BlockShape.uniform 1 d hd).length =>
      (fun i : Fin (2 + 1) => LT (![x₀, x₀ + s₀, x₀] i) ρ)
        ⟨2 + j, by have := j.isLt; change (j : ℕ) < 1 at this; omega⟩) (by
      funext j
      obtain ⟨_ | k, hk⟩ := j
      · rfl
      · exact absurd hk (by change ¬ k + 1 < 1; omega)) hJ₂
  refine kpSingletonFirst_isIrreducible hζ H hH hn hA c hc ψ hψ D ε hd
    (fun i : Fin (2 + 1) => LT (![x₀, x₀ + s₀, x₀] i) ρ) (fun _ => hLirr _) (fun _ => hLq _) (ϖ)
    (fun i => zf (![x₀, x₀ + s₀, x₀] i)) (fun i => hzf _) rfl (fun h => by
      have h' := hzinj h
      change x₀ + s₀ = x₀ at h'
      linarith) Z₁ Z₂ hZ₁ hZ₂ m₁ ω₁ hJx m₂ ω₂ hJy
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos (by norm_num) hd)
      (BlockShape.uniform (2 + 1) d hd)) ?_ ω P hP ?_
  · -- products of two copies of `ρ ν ^ x` are irreducible
    intro u v hu hv
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd rfl hu
      | exact absurd rfl hv
      | exact kpCuspidal_uniformSquare_isIrreducible hζ H hH hn hA c hc ψ hψ D ε hd (LT x₀ ρ)
          (hLirr x₀) (hLq x₀)
  · -- an irreducible subrepresentation with the single word `ρν^x, ρν^{x+s₀}, ρν^x`
    intro T hT _ ωT XT hXT ⟨eT⟩
    obtain ⟨s, χ₀, hχ₀, hnorm₀, hu⟩ := exists_unitarizable_kpLineTwist H hn hA c hc ψ D ε hd ρ
      hirr hq
    have hred := hasReducibleTensorInduction_of_isKPReducibilityExponent hζ H hH hn hA c hc ψ hψ D
      ε hd ρ hirr hexp
    obtain ⟨ω', hJT'⟩ := kpLineTwist_jacquet_tensor H hn hA c hc ψ D ε hd (k := 2 + 1)
      (by norm_num) T (fun i : Fin (2 + 1) => LT (![x₀, x₀ + s₀, x₀] i) ρ) _ ωT XT hXT eT (s - x₀)
    have hJT'' : IsGenuineMetaplecticTensorProduct (BlockShape.uniform (2 + 1) d hd) n
        ((𝒢) ((2 + 1) * d)) hn (D ((2 + 1) * d)) ε
        (fun i => (KK) ((BlockShape.uniform (2 + 1) d hd).size i)) H c
        (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos (by norm_num) hd)
          (BlockShape.uniform (2 + 1) d hd)) hA
        (fun i => D ((BlockShape.uniform (2 + 1) d hd).size i)) (by norm_num)
        (fun i => LT (s - x₀ + ![x₀, x₀ + s₀, x₀] i) ρ) ω'
        ((kpNormalizedJacquet ((𝒢) ((2 + 1) * d)) (D ((2 + 1) * d)) hn ε
          (BlockShape.uniform (2 + 1) d hd)).obj (LT (s - x₀) T)) := by
      refine IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences _ n _ hn
        (D ((2 + 1) * d)) ε _ H c _ hA _ (by norm_num) ?_ hJT'
      intro i
      let := (D d).topology
      have h := isKPWeaklyEquivalent_of_iso (inl ((𝒢) d)) (projection ((𝒢) d))
        (D d).continuous_projection (projection_inl ((𝒢) d)) n hn ε
        (kpRealPowerTwistAddIso (inl ((𝒢) d)) (projection ((𝒢) d)) (D d).continuous_projection
          (projection_inl ((𝒢) d)) ε (s - x₀) (![x₀, x₀ + s₀, x₀] i) ρ)
      exact h
    have hT' : (LT (s - x₀) T).obj.IsIrreducible :=
      (kpRealPowerTwist_isIrreducible_iff (inl ((𝒢) ((2 + 1) * d))) (projection ((𝒢) ((2 + 1) * d)))
        (D ((2 + 1) * d)).continuous_projection (projection_inl ((𝒢) ((2 + 1) * d))) ε _ T).mpr hT
    exact kpLine_false_of_middle_word hζ H hH hn hA c hc ψ hψ D ε hd ρ hirr hq s χ₀ hχ₀ hnorm₀ hu
      hs₀ hred (fun i : Fin (1 + 2) => s - x₀ + ![x₀, x₀ + s₀, x₀] i)
      (by show s - x₀ + x₀ = s; ring) (by show s - x₀ + (x₀ + s₀) = s + s₀; ring)
      (by show s - x₀ + x₀ = s; ring) (LT (s - x₀) T) hT' _ ω' hJT''

end KPFamily

end Langlands.KazhdanPatterson
