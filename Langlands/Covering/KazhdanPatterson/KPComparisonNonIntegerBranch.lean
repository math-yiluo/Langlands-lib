import Langlands.Covering.KazhdanPatterson.KPComparisonCenteredTensor
import Langlands.Covering.KazhdanPatterson.KPComparisonProfileObstruction
import Langlands.Covering.KazhdanPatterson.KPUnitarizableSocleCuspidal
import Langlands.Covering.KazhdanPatterson.KPAdjacentReducibility

/-! # The non-integer ratio of two positive reducibility points -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

/-- On a comparison shuffle, the products of the centered norms over the proper nonempty
prefixes are below one when `k < a < k + 1` and `0 < b < 1`. -/
theorem prod_reducibilityComparisonCenteredNorm_prefix_lt_one {k : ℕ} {a b : ℝ}
    (ha : (k : ℝ) < a) (ha' : a < (k : ℝ) + 1) (hb : 0 < b) (hb' : b < 1)
    {e : Equiv.Perm (Fin (k + 2))} (he : IsReducibilityComparisonShuffle e)
    {j : ℕ} (hj₀ : 0 < j) (hj : j < k + 2) :
    ∏ p ∈ Finset.univ.filter (fun p : Fin (k + 2) => p.val < j),
      reducibilityComparisonCenteredNorm k a b (reducibilityComparisonWord k a (e p)) < 1 := by
  have hsum := sum_reducibilityComparisonWord_centered_prefix_pos ha ha' he hj₀ hj
  have hre : ∑ i : Fin j, (reducibilityComparisonWord k a (e (Fin.castLE hj.le i)) -
        reducibilityComparisonMean k a) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) => p.val < j),
        (reducibilityComparisonWord k a (e p) - reducibilityComparisonMean k a) := by
    refine Finset.sum_bij (fun i _ => Fin.castLE hj.le i) (fun i _ => ?_) (fun i _ i' _ h => ?_)
      (fun p hp => ?_) (fun i _ => rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
      exact i.isLt
    · exact Fin.castLE_injective hj.le h
    · have hp' : p.val < j := (Finset.mem_filter.mp hp).2
      exact ⟨⟨p.val, hp'⟩, Finset.mem_univ _, Fin.ext rfl⟩
  unfold reducibilityComparisonCenteredNorm
  rw [← Real.rpow_sum_of_pos hb, ← hre]
  exact Real.rpow_lt_one hb.le hb' hsum

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "GG" => fun s =>
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)
local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)

omit [NeZero n] in
/-- `s` is a positive reducibility point of `ρ`: `s > 0`, and some metaplectic tensor product of
`(ρ, ρ ν ^ s)` on the shape `(r, r)` has reducible normalized induction. -/
def IsKPPositiveReducibilityPoint {r : ℕ} (h : 0 < r) (ρ : KPFamilyRep (KK) H c ε D r)
    (s : ℝ) : Prop :=
  0 < s ∧ HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
    Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
      (kpLineTwist H hn hA c hc ψ ε D s ρ))

set_option maxHeartbeats 8000000 in
include hH hψ in
/-- **No two positive reducibility points with non-integer ratio.** Let `ρ` be an irreducible
quasicuspidal genuine representation of the Kazhdan–Patterson cover of rank `r > 0`, and let `k`
be a positive integer with `k < a < k + 1`. Then `s` and `s a` are not both positive reducibility
points of `ρ`. -/
theorem false_of_nonInteger_reducibility_ratio {r : ℕ} (h : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal ((GG) r) (D r) hn ρ.obj.representation)
    {s : ℝ} {k : ℕ} (hk : 0 < k) {a : ℝ} (hka : (k : ℝ) < a) (hak : a < (k : ℝ) + 1)
    (hpt : IsKPPositiveReducibilityPoint H hn hA c hc ψ ε D h ρ s)
    (hpt' : IsKPPositiveReducibilityPoint H hn hA c hc ψ ε D h ρ (s * a)) : False := by
  obtain ⟨hs, hred⟩ := hpt
  obtain ⟨-, hred'⟩ := hpt'
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  let B := BlockShape.uniform (k + 2) r h
  let N := (k + 2) * r
  let : TopologicalSpace ((GG) N).Extension := (D N).topology
  -- centering
  obtain ⟨t, χ₀, hχ₀, hnorm₀⟩ := exists_kpLineTwist_centralCharacter_norm H hn hA c hc ψ ε D h ρ
    hirr (-(s * reducibilityComparisonMean k a))
  let ρ₀ := kpLineTwist H hn hA c hc ψ ε D t ρ
  have hirr₀ : ρ₀.obj.IsIrreducible :=
    (kpRealPowerTwist_isIrreducible_iff (inl ((GG) r)) (projection ((GG) r))
      (D r).continuous_projection (projection_inl ((GG) r)) ε t ρ).mpr hirr
  have hq₀ : IsKPQuasicuspidal ((GG) r) (D r) hn ρ₀.obj.representation :=
    (isKPQuasicuspidal_realPowerTwist_iff ((GG) r) (D r) hn t ρ.obj.representation).mpr hq
  have hred₀ := hasReducibleTensorInduction_shift H hn hA c hc ψ ε D h ρ s t hred
  have hred₀' := hasReducibleTensorInduction_shift H hn hA c hc ψ ε D h ρ (s * a) t hred'
  -- the tensor of the centered comparison word
  let mτ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (by positivity : 0 < N) B
  obtain ⟨ωτ, τ, hτ⟩ :=
    exists_comparisonWordFamily_tensor hζ H hH hn hA c hc ψ hψ ε D h ρ₀ hirr₀ s k a
  -- its socle
  have hϖ := residueNormalizedAbsoluteValue_uniformizerUnit_lt_one (F := F)
  obtain ⟨χ, V, hχ, hreg, -, hsoc, hprof⟩ := comparisonWordFamily_exists_socle hζ H hH hn hA c hc
    ψ hψ ε D h ρ₀ hirr₀ hq₀ hs hka (rfl : s * a = s * a) hred₀ hred₀' (ϖ) hϖ mτ ωτ τ hτ
  -- unitary central character
  have hωn := comparisonWordFamily_tensor_norm_character_eq_one H hn hA c hc ψ ε D h ρ₀ s k a χ₀
    hχ₀ hnorm₀ mτ ωτ τ hτ
  -- block scalars of the uniformizer
  let b := LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ)) ^ (n * r) : F) ^ s
  let zf : Fin (k + 2) → ℂ := fun i =>
    (kpLineTwistCentralCharacter H hn hA c hc ψ (s * reducibilityComparisonWord k a i) χ₀
      ⟨coverScalarPower ((GG) r) n (ϖ), coverScalarPower_mem_center ((GG) r) n hA (ϖ)⟩ : ℂ)
  have hzf := fun i => comparisonWordFamily_coverScalarPower_centeredNorm H hn hA c hc ψ ε D ρ₀ s
    k a χ₀ hχ₀ hnorm₀ i
  have hzn : ∀ i, ‖zf i‖ =
      reducibilityComparisonCenteredNorm k a b (reducibilityComparisonWord k a i) :=
    fun i => (hzf i).2
  have hzτ : ∀ (i : Fin (k + 2)) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower B ((GG) N)
        (fun i => (KK) (B.size i)) H c mτ n i (ϖ)) v = zf i • v := fun i =>
    hτ.blockScalarPower_action B n ((GG) N) hn (D N) ε (fun i => (KK) (B.size i)) H c mτ hA
      (fun i => D (B.size i)) (by change 0 < k + 2; omega) i (ϖ) (zf i) (hzf i).1
  have hb0 : 0 < b := by
    apply Real.rpow_pos_of_pos
    apply AbsoluteValue.pos
    exact pow_ne_zero _ (Units.ne_zero _)
  have hb1 : b < 1 := by
    apply Real.rpow_lt_one (AbsoluteValue.nonneg _ _) _ hs
    rw [AbsoluteValue.map_pow]
    have hnr : n * r ≠ 0 := Nat.mul_ne_zero (NeZero.ne n) (by omega)
    exact pow_lt_one₀ (AbsoluteValue.nonneg _ _) hϖ hnr
  -- cuspidality of the transported tensor
  have hlamq : ∀ i, IsKPQuasicuspidal ((GG) r) (D r) hn
      (comparisonWordFamily H hn hA c hc ψ ε D ρ₀ s k a i).obj.representation := fun i =>
    (isKPQuasicuspidal_realPowerTwist_iff ((GG) r) (D r) hn _ ρ₀.obj.representation).mpr hq₀
  have hAc := isKPStandardCuspidal_pullback_of_tensor' hn H c ε hA ((GG) N) (D N)
    (BlockShape.leviRootSubsetEquiv N B) B (kpRootShape_leviRootSubsetEquiv N B)
    (by change 0 < k + 2; omega) (fun i => (KK) (B.size i)) mτ (fun i => D (B.size i))
    (comparisonWordFamily H hn hA c hc ψ ε D ρ₀ s k a) hlamq ωτ τ hτ
  -- the socle as an injective morphism
  obtain ⟨hVirr, j, hj, -⟩ := hsoc
  let ι : V ⟶ _ := SmoothRep.ofHom j
  -- unitarizability by the Casselman criterion
  obtain ⟨π, hπirr, hπadm, hπunit, ⟨hπV⟩⟩ :=
    exists_isUnitarizable_of_profileNorms_of_standardCuspidal h ((GG) N)
      (fun i => (KK) (B.size i)) H c mτ (D N) hn ε (by omega) τ hAc hτ.1 zf hzτ χ hχ hreg ωτ hωn
      hτ.2.1 V hVirr ι hj (fun j hj₀ hjm e he => by
        have hpre := prod_reducibilityComparisonCenteredNorm_prefix_lt_one hka hak hb0 hb1
          (hprof e he) hj₀ hjm
        simpa only [hzn] using hpre)
  -- non-unitarizability by the opposite Jacquet obstruction
  have hπnt : Nontrivial π.obj := by
    let : π.obj.representation.IsIrreducible := hπirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ ((GG) N).Extension) π.obj.representation.asModule
  let ι' := hπV.hom ≫ ι
  have hι' : Function.Injective (SmoothRep.hom ι') := by
    intro x y hxy
    have hx := hj hxy
    have hinj : Function.Injective (SmoothRep.hom hπV.hom) := by
      intro u v huv
      have hu : SmoothRep.hom (hπV.hom ≫ hπV.inv) u = SmoothRep.hom hπV.inv (SmoothRep.hom hπV.hom u) :=
        rfl
      have hv : SmoothRep.hom (hπV.hom ≫ hπV.inv) v = SmoothRep.hom hπV.inv (SmoothRep.hom hπV.hom v) :=
        rfl
      rw [hπV.hom_inv_id] at hu hv
      exact hu.trans ((congrArg (SmoothRep.hom hπV.inv) huv).trans hv.symm)
    exact hinj hx
  exact kp_not_isUnitarizable_of_comparisonShuffleProfiles (hd := h) (σ := (GG) N)
    (κ := fun i => (KK) (B.size i)) (H := H) (c := c) (mB := mτ) (D := D N) (hn := hn) ε hk hka
    hak hb0 hb1 τ hAc hτ.1 zf hzτ χ hχ hreg π ι' hι' hπadm hzn (fun e he => hprof e (he.of_iso h ((GG) N) (D N) hn hπV)) hπunit

end Langlands.KazhdanPatterson
