import Langlands.Covering.KazhdanPatterson.KPGeometricSocleJacquet
import Langlands.Covering.KazhdanPatterson.KPComparisonCenteredTensor
import Langlands.Covering.KazhdanPatterson.KPComparisonWordFamily
import Langlands.Covering.KazhdanPatterson.KPUnitarizableSocleCuspidal
import Langlands.Covering.KazhdanPatterson.KPUniformBlockScalarRegularity
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle

/-! # Unitarizable socles of descending lines of a cuspidal representation -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

/-- A permutation of `Fin m` whose inverse sends every consecutive pair `p, p + 1` to an
increasing pair is the identity. -/
theorem perm_eq_one_of_adjacent_lt {m : ℕ} (e : Equiv.Perm (Fin m))
    (h : ∀ (p : ℕ) (hp : p + 1 < m), e.symm ⟨p, by omega⟩ < e.symm ⟨p + 1, hp⟩) : e = 1 := by
  have key : ∀ (j i : ℕ) (hi : i < m) (hj : j < m), i < j → e.symm ⟨i, hi⟩ < e.symm ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro i hi hj hij; omega
    | succ j ih =>
      intro i hi hj hij
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h' | h'
      · exact (ih i hi (by omega) h').trans (h j hj)
      · subst h'
        exact h i hj
  have hmono : StrictMono e.symm := fun i j hij => key j.val i.val i.isLt j.isLt hij
  have hid : (e.symm : Fin m → Fin m) = id :=
    (hmono.range_inj_of_wellFoundedLT strictMono_id).mp
      (by rw [Set.range_id, Equiv.range_eq_univ])
  refine Equiv.ext fun i => ?_
  have h1 := congrFun hid (e i)
  rw [Equiv.symm_apply_apply] at h1
  exact h1.symm

/-- The sum of an arithmetic progression:
`∑_{i < j} (b - t i - c) = j (b - c) - t j (j - 1) / 2`. -/
theorem sum_range_descendingLine (b t c : ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range j, (b - t * (i : ℝ) - c) = j * (b - c) - t * (j * (j - 1) / 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- A sum over the first `j ≤ m` elements of `Fin m` is a sum over `range j`. -/
theorem sum_filter_val_lt_eq_sum_range {m j : ℕ} (hj : j ≤ m) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin m => p.val < j), f p.val =
      ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) m,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- If the terms `b - t i - c` (`i < m`, `t > 0`) sum to zero, every proper nonempty prefix
sum is positive. -/
theorem sum_range_descendingLine_pos {b t c : ℝ} (ht : 0 < t) {m : ℕ}
    (hsum : ∑ i : Fin m, (b - t * ((i : ℕ) : ℝ) - c) = 0) {j : ℕ} (hj₀ : 0 < j) (hjm : j < m) :
    0 < ∑ i ∈ Finset.range j, (b - t * (i : ℝ) - c) := by
  have hsum' : ∑ i ∈ Finset.range m, (b - t * (i : ℝ) - c) = 0 := by
    rw [← hsum]
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => b - t * (i : ℝ) - c) m).symm
  rw [sum_range_descendingLine] at hsum' ⊢
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbc : b - c = t * ((m : ℝ) - 1) / 2 := by
    have h1 : (m : ℝ) * ((b - c) - t * ((m : ℝ) - 1) / 2) = 0 := by
      rw [← hsum']
      ring
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hm0.ne'
    · linarith
  rw [hbc]
  have hj0' : (0 : ℝ) < j := by exact_mod_cast hj₀
  have hjm' : (j : ℝ) < m := by exact_mod_cast hjm
  have heq : (j : ℝ) * (t * ((m : ℝ) - 1) / 2) - t * (j * (j - 1) / 2) =
      t * j * ((m : ℝ) - j) / 2 := by ring
  rw [heq]
  exact div_pos (mul_pos (mul_pos ht hj0') (sub_pos.mpr hjm')) two_pos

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
/-- The `n`-th power of a lifted scalar `a` acts on `ρ ν ^ y` by `|a ^ (n r)| ^ y · z₀`, where
`z₀` is its scalar on `ρ`. -/
theorem kpLineTwist_coverScalarPower {r : ℕ} (ρ : KPFamilyRep (KK) H c ε D r) (a : Fˣ) (z₀ : ℂ)
    (hz₀ : letI := (D r).topology; ∀ v : ρ.obj,
      ρ.obj.representation (coverScalarPower ((GG) r) n a) v = z₀ • v)
    (y : ℝ) :
    letI := (D r).topology
    ∀ v : (kpLineTwist H hn hA c hc ψ ε D y ρ).obj,
      (kpLineTwist H hn hA c hc ψ ε D y ρ).obj.representation
          (coverScalarPower ((GG) r) n a) v =
        ((((LocalField.residueNormalizedAbsoluteValue F ((a : F) ^ (n * r))) ^ y : ℝ) : ℂ) *
          z₀) • v := by
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  intro v
  have hdet : GeneralLinear.determinant (projection ((GG) r) (coverScalarPower ((GG) r) n a)) =
      a ^ (n * r) := by
    rw [projection_coverScalarPower, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      pow_mul]
  let w : ρ.obj := v
  change (((LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) (coverScalarPower ((GG) r) n a)) : F)) ^
        y : ℝ) : ℂ) • ρ.obj.representation (coverScalarPower ((GG) r) n a) w = _
  rw [hdet, hz₀ w, smul_smul, Units.val_pow_eq_pow_val]
  rfl

omit [NeZero n] in
/-- If `ρ` has a central character `χ₀` of norm `|det| ^ (-c₀)`, the `n`-th power of the lifted
uniformizer acts on `ρ ν ^ y` by the scalar of `kpLineTwistCentralCharacter y χ₀`, of norm
`|ϖ ^ (n r)| ^ (y - c₀)`. -/
theorem kpLineTwist_coverScalarPower_centeredNorm {r : ℕ}
    (ρ : KPFamilyRep (KK) H c ε D r)
    (χ₀ : Subgroup.center ((GG) r).Extension →* ℂˣ)
    (hχ₀ : letI := (D r).topology; ρ.obj.HasCentralCharacter χ₀) (c₀ : ℝ)
    (hnorm₀ : ∀ z, ‖(χ₀ z : ℂ)‖ = (LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) z) : F)) ^ (-c₀))
    (y : ℝ) :
    letI := (D r).topology
    (∀ v : (kpLineTwist H hn hA c hc ψ ε D y ρ).obj,
      (kpLineTwist H hn hA c hc ψ ε D y ρ).obj.representation
        (coverScalarPower ((GG) r) n (ϖ)) v =
      (kpLineTwistCentralCharacter H hn hA c hc ψ y χ₀
        ⟨coverScalarPower ((GG) r) n (ϖ), coverScalarPower_mem_center ((GG) r) n hA (ϖ)⟩ : ℂ) •
        v) ∧
    ‖(kpLineTwistCentralCharacter H hn hA c hc ψ y χ₀
        ⟨coverScalarPower ((GG) r) n (ϖ), coverScalarPower_mem_center ((GG) r) n hA (ϖ)⟩ : ℂ)‖ =
      LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * r)) ^ (y - c₀) := by
  let cs : Subgroup.center ((GG) r).Extension :=
    ⟨coverScalarPower ((GG) r) n (ϖ), coverScalarPower_mem_center ((GG) r) n hA (ϖ)⟩
  refine ⟨fun v => kpLineTwist_hasCentralCharacter H hn hA c hc ψ ε D _ ρ χ₀ hχ₀ cs v, ?_⟩
  have hdet : GeneralLinear.determinant (projection ((GG) r) (coverScalarPower ((GG) r) n (ϖ))) =
      (ϖ) ^ (n * r) := by
    rw [projection_coverScalarPower, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      pow_mul]
  have hbase : LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) (cs : ((GG) r).Extension)) : F) =
        LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * r)) := by
    change LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) (coverScalarPower ((GG) r) n (ϖ))) : F) = _
    rw [hdet, Units.val_pow_eq_pow_val]
  rw [norm_kpLineTwistCentralCharacter H hn hA c hc ψ _ _ χ₀ hnorm₀ cs, hbase]
  congr 1
  ring

set_option maxHeartbeats 40000000 in
include hH hψ in
/-- **The unitarizable socle of a centered descending line.** Let `ρ` be an irreducible
quasicuspidal genuine representation of the Kazhdan–Patterson cover of rank `r > 0` with a central
character `χ₀` of norm `|det| ^ (-c₀)`, let `t > 0`, and suppose some metaplectic tensor product of
`(ρ, ρ ν ^ t)` on the shape `(r, r)` has reducible normalized induction. Let `m > 0` and `b₀` be
such that the exponents `b₀ - t i` (`i < m`) have mean `c₀`. Then there is an irreducible,
admissible, unitarizable genuine representation `π` of the cover of rank `m r` whose normalized
Jacquet module along the uniform shape with `m` blocks of size `r` is a metaplectic tensor product
of the descending line `ρ ν ^ b₀, ρ ν ^ (b₀ - t), …, ρ ν ^ (b₀ - (m - 1) t)`, for the Hilbert-symbol
block comparison. -/
theorem exists_unitarizable_descendingLine_block {r : ℕ} (h : 0 < r) {m : ℕ} (hm : 0 < m)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal ((GG) r) (D r) hn ρ.obj.representation)
    (χ₀ : Subgroup.center ((GG) r).Extension →* ℂˣ)
    (hχ₀ : letI := (D r).topology; ρ.obj.HasCentralCharacter χ₀) (c₀ : ℝ)
    (hnorm₀ : ∀ z, ‖(χ₀ z : ℂ)‖ = (LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) z) : F)) ^ (-c₀))
    {t : ℝ} (ht : 0 < t)
    (hred : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D t ρ)))
    (b₀ : ℝ) (hsum : ∑ i : Fin m, (b₀ - t * ((i : ℕ) : ℝ) - c₀) = 0) :
    ∃ (π : KPFamilyRep (KK) H c ε D (m * r))
      (ω : Subgroup.center ((GG) (m * r)).Extension →* ℂˣ),
      (letI := (D (m * r)).topology; π.obj.IsIrreducible) ∧
      (letI := (D (m * r)).topology; π.obj.IsAdmissible) ∧
      (letI := (D (m * r)).topology; IsUnitarizable π.obj.representation) ∧
      IsGenuineMetaplecticTensorProduct (BlockShape.uniform m r h) n ((GG) (m * r)) hn
        (D (m * r)) ε (fun i => (KK) ((BlockShape.uniform m r h).size i)) H c
        (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos hm h)
          (BlockShape.uniform m r h)) hA
        (fun i => D ((BlockShape.uniform m r h).size i)) hm
        (fun i => kpLineTwist H hn hA c hc ψ ε D (b₀ - t * ((i : ℕ) : ℝ)) ρ) ω
        ((kpNormalizedJacquet ((GG) (m * r)) (D (m * r)) hn ε
          (BlockShape.uniform m r h)).obj π) := by
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  let B := BlockShape.uniform m r h
  let N := m * r
  let : TopologicalSpace ((GG) N).Extension := (D N).topology
  let lam : Fin m → KPFamilyRep (KK) H c ε D r := fun i =>
    kpLineTwist H hn hA c hc ψ ε D (b₀ - t * ((i : ℕ) : ℝ)) ρ
  have hlam : ∀ i, (lam i).obj.IsIrreducible := fun i =>
    (kpRealPowerTwist_isIrreducible_iff (inl ((GG) r)) (projection ((GG) r))
      (D r).continuous_projection (projection_inl ((GG) r)) ε _ ρ).mpr hirr
  have hlamq : ∀ i, IsKPQuasicuspidal ((GG) r) (D r) hn (lam i).obj.representation := fun i =>
    (isKPQuasicuspidal_realPowerTwist_iff ((GG) r) (D r) hn _ ρ.obj.representation).mpr hq
  have hlamω : ∀ i, ∃ ω : Subgroup.center ((GG) r).Extension →* ℂˣ,
      ∀ (z : Subgroup.center ((GG) r).Extension) (v : (lam i).obj),
        (lam i).obj.representation (z : ((GG) r).Extension) v = (ω z : ℂ) • v := fun i =>
    exists_centralCharacter_of_irreducible_localCover ((GG) r) (D r) (lam i).obj (hlam i)
  let mτ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.mul_pos hm h) B
  -- a metaplectic tensor product of the line
  obtain ⟨ωτ, τ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct_some_centralCharacter
    B n ((GG) N) hn (D N) ε (fun i => (KK) (B.size i)) H c mτ hA (fun i => D (B.size i)) hm
    lam hlam (Nat.mul_pos hm h) (kpHilbertPairing_skew hζ H hH)
    (kpHilbertPairing_radical hζ H hH) (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ N)
    (fun i => kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ _)
  -- its ambient central character is unitary
  let χl : Fin m → (Subgroup.center ((GG) r).Extension →* ℂˣ) := fun i =>
    kpLineTwistCentralCharacter H hn hA c hc ψ (b₀ - t * ((i : ℕ) : ℝ)) χ₀
  let sx : Fin m → ℝ := fun i => b₀ - t * ((i : ℕ) : ℝ) - c₀
  have hχl : ∀ i, (lam i).obj.HasCentralCharacter (χl i) := fun i =>
    kpLineTwist_hasCentralCharacter H hn hA c hc ψ ε D _ ρ χ₀ hχ₀
  have hNorm : HasBlockCentralNormExponents B (fun i => (KK) (B.size i)) H c χl sx := by
    intro i w
    refine (norm_kpLineTwistCentralCharacter H hn hA c hc ψ (b₀ - t * ((i : ℕ) : ℝ)) _ χ₀
      hnorm₀ w).trans ?_
    congr 1
    simp only [sx]
    ring
  have hs : ∑ i, (B.size i : ℝ) * sx i = 0 := by
    change ∑ i : Fin m, (r : ℝ) * (b₀ - t * ((i : ℕ) : ℝ) - c₀) = 0
    rw [← Finset.mul_sum, hsum, mul_zero]
  have hωn : ∀ z, ‖(ωτ z : ℂ)‖ = 1 := fun z =>
    hτ.norm_character_eq_one_of_weighted_sum_eq_zero B n ((GG) N) hn (D N) ε
      (fun i => (KK) (B.size i)) H c mτ hA (fun i => D (B.size i)) hm χl hχl sx hNorm hs z
  -- the block scalars of the uniformizer
  let Bϖ := LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * r))
  let zf : Fin m → ℂ := fun i =>
    (kpLineTwistCentralCharacter H hn hA c hc ψ (b₀ - t * ((i : ℕ) : ℝ)) χ₀
      ⟨coverScalarPower ((GG) r) n (ϖ), coverScalarPower_mem_center ((GG) r) n hA (ϖ)⟩ : ℂ)
  have hzf := fun i : Fin m => kpLineTwist_coverScalarPower_centeredNorm H hn hA c hc ψ ε D ρ χ₀
    hχ₀ c₀ hnorm₀ (b₀ - t * ((i : ℕ) : ℝ))
  have hzn : ∀ i, ‖zf i‖ = Bϖ ^ (b₀ - t * ((i : ℕ) : ℝ) - c₀) := fun i => (hzf i).2
  have hzτ : ∀ (i : Fin m) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower B ((GG) N)
        (fun i => (KK) (B.size i)) H c mτ n i (ϖ)) v = zf i • v := fun i =>
    hτ.blockScalarPower_action B n ((GG) N) hn (D N) ε (fun i => (KK) (B.size i)) H c mτ hA
      (fun i => D (B.size i)) hm i (ϖ) (zf i) (hzf i).1
  have hϖ := residueNormalizedAbsoluteValue_uniformizerUnit_lt_one (F := F)
  have hnr : n * r ≠ 0 := Nat.mul_ne_zero (NeZero.ne n) (by omega)
  have hB0 : 0 < Bϖ := AbsoluteValue.pos _ (pow_ne_zero _ (Units.ne_zero _))
  have hB1 : Bϖ < 1 := by
    change LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * r)) < 1
    rw [AbsoluteValue.map_pow]
    exact pow_lt_one₀ (AbsoluteValue.nonneg _ _) hϖ hnr
  have hzinj : Function.Injective zf := by
    intro i j hij
    have h1 : ‖zf i‖ = ‖zf j‖ := congrArg norm hij
    rw [hzn, hzn] at h1
    have hlog : Real.log Bϖ ≠ 0 := by
      intro h0
      rcases Real.log_eq_zero.mp h0 with h0 | h0 | h0 <;> linarith
    have h3 := congrArg Real.log h1
    rw [Real.log_rpow hB0, Real.log_rpow hB0] at h3
    have h4 := mul_right_cancel₀ hlog h3
    have h5 : t * ((i : ℕ) : ℝ) = t * ((j : ℕ) : ℝ) := by linarith
    have h6 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := mul_left_cancel₀ ht.ne' h5
    exact Fin.ext (by exact_mod_cast h6)
  -- the transported tensor: cuspidal, with a regular central character
  have hAc := isKPStandardCuspidal_pullback_of_tensor' hn H c ε hA ((GG) N) (D N)
    (BlockShape.leviRootSubsetEquiv N B) B (kpRootShape_leviRootSubsetEquiv N B) hm
    (fun i => (KK) (B.size i)) mτ (fun i => D (B.size i)) lam hlamq ωτ τ hτ
  let A := SmoothRep.pullback (kpShapeLeviEquiv ((GG) N) (D N)
    (BlockShape.leviRootSubsetEquiv N B) (kpRootShape_leviRootSubsetEquiv N B)) τ.obj
  have hAirr : A.IsIrreducible := (smoothPullback_isIrreducible_iff _ τ.obj).mpr hτ.1
  obtain ⟨χ, -, hχ⟩ := exists_kpLeviCentralCharacter ((GG) N) (D N) hn
    (BlockShape.leviRootSubsetEquiv N B) A hAirr
  have hreg : IsKPUniformRegularCharacter h ((GG) N) χ :=
    isKPUniformRegularCharacter_of_blockScalarPower_of_isIrreducible h ((GG) N)
      (fun i => (KK) (B.size i)) H c mτ (D N) τ.obj hτ.1 (ϖ) zf hzinj hzτ χ hχ
  obtain ⟨hfin, V, hV, -⟩ := kpUniformInduction_isIrreducibleSocle_of_regular h ((GG) N) (D N) hn
    A hAirr hAc χ hχ hreg
  -- every adjacent merge is reducible
  have hadj : ∀ (p : ℕ) (hp : p + 1 < m), ¬ ((kpLeviInduction ((GG) N) (D N) hn
      (kpUniform_roots_subset_adjacentMerge h hp)).obj A).IsIrreducible := by
    intro p hp
    have hdesc := hasReducibleTensorInduction_descending hζ H hH hn hA c hc ψ hψ ε D h ρ hirr hq
      t (b₀ - t * ((p + 1 : ℕ) : ℝ)) hred
    have h₀ : (fun j : Fin (BlockShape.uniform 2 r h).length =>
        lam ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩)
          ⟨0, Nat.zero_lt_two⟩ =
        kpLineTwist H hn hA c hc ψ ε D (b₀ - t * ((p + 1 : ℕ) : ℝ) + t) ρ := by
      change kpLineTwist H hn hA c hc ψ ε D (b₀ - t * ((p + 0 : ℕ) : ℝ)) ρ = _
      congr 1
      push_cast
      ring
    have h₁ : (fun j : Fin (BlockShape.uniform 2 r h).length =>
        lam ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩)
          ⟨1, Nat.one_lt_two⟩ =
        kpLineTwist H hn hA c hc ψ ε D (b₀ - t * ((p + 1 : ℕ) : ℝ)) ρ := rfl
    obtain ⟨mB, ω₂, τ₂, hτ₂, hred₂⟩ := HasReducibleTensorInduction.uniformTwo_of_twoBlocks (KK)
      hn H c ε D hA h _ _
      (fun j : Fin (BlockShape.uniform 2 r h).length =>
        lam ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩) h₀ h₁ hdesc
    have hz : zf ⟨p, by omega⟩ ≠ zf ⟨p + 1, hp⟩ := fun hz => by
      have := congrArg Fin.val (hzinj hz)
      simp at this
    exact not_isIrreducible_kpLeviInduction_adjacentMerge hζ H hH hn hA c hc ψ hψ ε D h hp lam
      hlam hlamω hlamq (ϖ) zf (fun i => (hzf i).1) hz mB ω₂ τ₂ hτ₂ hred₂ mτ ωτ τ hτ
  -- the only Jacquet profile of the socle is the identity
  have hprof : ∀ e : Equiv.Perm (Fin m), HasKPUniformProfile h ((GG) N) (D N) hn A V e →
      e = 1 := by
    intro e he
    apply perm_eq_one_of_adjacent_lt
    intro p hp
    exact HasKPUniformProfile.adjacent_lt_of_not_isIrreducible h ((GG) N) (D N) hn hp A hAirr
      hAc χ hχ hreg hfin V hV (hadj p hp) e he
  have hnorm : ∀ j : ℕ, 0 < j → j < m → ∀ e : Equiv.Perm (Fin m),
      HasKPUniformProfile h ((GG) N) (D N) hn A V e →
      ∏ p ∈ Finset.univ.filter (fun p : Fin m => p.val < j), ‖zf (e p)‖ < 1 := by
    intro j hj₀ hjm e he
    rw [hprof e he]
    simp only [Equiv.Perm.one_apply, hzn]
    rw [← Real.rpow_sum_of_pos hB0]
    apply Real.rpow_lt_one hB0.le hB1
    rw [sum_filter_val_lt_eq_sum_range hjm.le (fun i : ℕ => b₀ - t * (i : ℝ) - c₀)]
    exact sum_range_descendingLine_pos ht hsum hj₀ hjm
  -- unitarizability by the Casselman criterion
  have hV' := hV
  obtain ⟨hVirr, j, hj, -⟩ := hV'
  let ι : V ⟶ _ := SmoothRep.ofHom j
  obtain ⟨π, hπirr, hπadm, hπunit, ⟨hπV⟩⟩ :=
    exists_isUnitarizable_of_profileNorms_of_standardCuspidal h ((GG) N)
      (fun i => (KK) (B.size i)) H c mτ (D N) hn ε hm τ hAc hτ.1 zf hzτ χ hχ hreg ωτ hωn
      hτ.2.1 V hVirr ι hj hnorm
  -- the Jacquet module of the socle from geometric block scalars
  have hZ : IsIrreducibleSocle ((kpLeviInduction ((GG) N) (D N) hn
      (Finset.subset_univ (BlockShape.leviRootSubsetEquiv N B))).obj A).representation
      (SmoothRep.pullback (kpWholeLeviEquiv ((GG) N) (D N)) π.obj).representation :=
    IsIrreducibleSocle.of_targetEquiv hV (SmoothRep.equivOfIso hπV.symm)
  obtain ⟨z₁, hz₁0, hz₁⟩ := exists_coverScalarPower_scalar H hn hA c hc ψ ε D ρ hirr (ϖ⁻¹)
  let B' := LocalField.residueNormalizedAbsoluteValue F (((ϖ⁻¹ : Fˣ) : F) ^ (n * r))
  have hB'0 : 0 < B' := AbsoluteValue.pos _ (pow_ne_zero _ (Units.ne_zero _))
  have hB'1 : 1 < B' := by
    have hmul : B' * Bϖ = 1 := by
      change LocalField.residueNormalizedAbsoluteValue F (((ϖ⁻¹ : Fˣ) : F) ^ (n * r)) *
        LocalField.residueNormalizedAbsoluteValue F (((ϖ : Fˣ) : F) ^ (n * r)) = 1
      rw [← AbsoluteValue.map_mul, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_pow, AbsoluteValue.map_one]
    by_contra hle
    push Not at hle
    have : B' * Bϖ < 1 := by
      calc B' * Bϖ ≤ 1 * Bϖ := mul_le_mul_of_nonneg_right hle hB0.le
        _ < 1 := by rw [one_mul]; exact hB1
    linarith
  let α : ℂ := ((B' ^ b₀ : ℝ) : ℂ) * z₁
  let β : ℝ := B' ^ (-t)
  have hα : α ≠ 0 := mul_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos hB'0 b₀).ne') hz₁0
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hB'0 _
  have hβ1 : β < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB'1 (neg_lt_zero.mpr ht)
  have hmember : ∀ j : Fin m, ∀ v : (lam j).obj,
      (lam j).obj.representation (coverScalarPower ((GG) r) n (ϖ⁻¹)) v =
        (α * (β : ℂ) ^ j.val) • v := by
    intro j v
    rw [kpLineTwist_coverScalarPower H hn hA c hc ψ ε D ρ (ϖ⁻¹) z₁ hz₁ _ v]
    have hreal : B' ^ (b₀ - t * ((j : ℕ) : ℝ)) = B' ^ b₀ * β ^ (j : ℕ) := by
      rw [show b₀ - t * ((j : ℕ) : ℝ) = b₀ + (-t) * ((j : ℕ) : ℝ) by ring, Real.rpow_add hB'0,
        Real.rpow_mul hB'0.le, Real.rpow_natCast]
    show (((B' ^ (b₀ - t * ((j : ℕ) : ℝ)) : ℝ) : ℂ) * z₁) • v = _
    rw [hreal]
    congr 1
    push_cast
    ring
  obtain ⟨φ⟩ := uniformSocle_normalizedJacquet_equiv_of_geometric_levi hn hA (KK) H c D ε h hm lam
    hlamq (ϖ⁻¹) α β hα hβ0 hβ1 hmember mτ ωτ τ hτ hadj π hZ
  refine ⟨π, ωτ, hπirr, hπadm, hπunit, ?_⟩
  exact IsGenuineMetaplecticTensorProduct.of_iso B n ((GG) N) hn (D N) ε
    (fun i => (KK) (B.size i)) H c mτ hA (fun i => D (B.size i)) hm
    (ObjectProperty.isoMk _ (SmoothRep.mkIso φ.symm)) hτ

end Langlands.KazhdanPatterson
