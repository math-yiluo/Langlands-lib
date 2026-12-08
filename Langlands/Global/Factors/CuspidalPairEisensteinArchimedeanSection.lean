import Langlands.Global.ArchimedeanLocalBlock
import Langlands.Global.Factors.CuspidalPairEisensteinOneplaceLaw
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockFlatWeight
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactTranslateCriterion

/-! # The single-place section of a cuspidal pair -/

noncomputable section

universe u

open NumberField
open Langlands.Automorphic Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open scoped Classical ContDiff Manifold Matrix.Norms.Operator NNReal

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanSection

open AdelicBlockParabolic AdelicBlockDeterminantCharacter PrimitiveAdelicHeight
open ArchimedeanPlaceModel FlatSection Oneplace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] [NumberField F] {𝕜 : Type} [RCLike 𝕜]
  {r t : ℕ} (P : ArchimedeanPlaceModel F 𝕜)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "G" => Langlands.GeneralLinear N 𝕜
local notation "Gₐ" => AdelicGL F N

/-- The parameter of the two-block height twist in local normalized induction. -/
def placeParameter (r t : ℕ) (s : ℂ) : Fin (blockShape r t).length → ℂ :=
  ![((t + 1 : ℕ) : ℂ) * s / ((r + t + 2 : ℕ) : ℂ),
    -((r + 1 : ℕ) : ℂ) * s / ((r + t + 2 : ℕ) : ℂ)]

private def placeLevi (m : (B).Levi 𝕜) : FullLevi F B :=
  fun i => P.inclusion ((B).size i) (m i)

private theorem completionComponent_eq_map {n : ℕ} (v : InfinitePlace F) (g : AdelicGL F n) :
    completionComponent v g = Matrix.GeneralLinearGroup.map
      ((evaluate v).comp (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeles F))) g := by
  apply Units.ext
  rfl

private theorem completionComponent_inclusion_same {n : ℕ} (g : Langlands.GeneralLinear n 𝕜) :
    completionComponent P.place (P.inclusion n g) =
      Matrix.GeneralLinearGroup.map P.ringEquiv.symm.toRingHom g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply P.ringEquiv.injective
  change P.component (P.inclusion n g) i j = P.ringEquiv (P.ringEquiv.symm (g i j))
  rw [P.component_inclusion, RingEquiv.apply_symm_apply]

private theorem inclusion_leviEmbedding (m : (B).Levi 𝕜) :
    P.inclusion N ((B).leviEmbedding 𝕜 m) = (B).leviEmbedding (Adeles F) (placeLevi P m) := by
  apply ext_components
  · rw [P.finite_inclusion]
    change (1 : FiniteAdelicGL F N) =
      Matrix.GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeles F))
        ((B).leviEmbedding (Adeles F) (placeLevi P m))
    erw [map_leviEmbedding (R := Adeles F)
      (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeles F)) B (placeLevi P m)]
    have he : (fun i => Matrix.GeneralLinearGroup.map
        (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeles F)) (placeLevi P m i)) =
        (1 : (B).Levi (FiniteAdeles F)) := funext fun i => P.finite_inclusion (m i)
    exact ((congrArg ((B).leviEmbedding _) he).trans (map_one _)).symm
  · intro v
    by_cases hv : v = P.place
    · subst v
      erw [completionComponent_inclusion_same, completionComponent_eq_map, map_leviEmbedding,
        map_leviEmbedding (R := Adeles F)
          ((evaluate P.place).comp (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeles F)))
          B (placeLevi P m)]
      congr 1
      funext i
      change Matrix.GeneralLinearGroup.map P.ringEquiv.symm.toRingHom (m i) =
        completionComponent P.place (P.inclusion ((B).size i) (m i))
      exact (completionComponent_inclusion_same P (m i)).symm
    · erw [P.completionComponent_inclusion_of_ne _ hv, completionComponent_eq_map,
        map_leviEmbedding (R := Adeles F)
          ((evaluate v).comp (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeles F))) B (placeLevi P m)]
      have he : (fun i => Matrix.GeneralLinearGroup.map
          ((evaluate v).comp (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeles F)))
            (placeLevi P m i)) = (1 : (B).Levi v.Completion) := by
        funext i
        rw [← completionComponent_eq_map]
        exact P.completionComponent_inclusion_of_ne (m i) hv
      exact ((congrArg ((B).leviEmbedding _) he).trans (map_one _)).symm

private theorem inclusion_entry_eq_one_entry {n : ℕ} (g : Langlands.GeneralLinear n 𝕜)
    (i j : Fin n) (h : g i j = (1 : Langlands.GeneralLinear n 𝕜) i j) :
    P.inclusion n g i j = (1 : AdelicGL F n) i j := by
  apply Prod.ext
  · funext v
    change completionComponent v (P.inclusion n g) i j = completionComponent v (1 : AdelicGL F n) i j
    by_cases hv : v = P.place
    · subst v
      apply P.ringEquiv.injective
      change P.component (P.inclusion n g) i j = P.component (1 : AdelicGL F n) i j
      simpa only [P.component_inclusion, map_one] using h
    · rw [P.completionComponent_inclusion_of_ne g hv, map_one]
  · change AdelicGL.finite F n (P.inclusion n g) i j = AdelicGL.finite F n 1 i j
    rw [P.finite_inclusion, map_one]

private theorem block_index_ne {i j : Fin (B).length} (a : Fin ((B).size i)) (b : Fin ((B).size j))
    (h : i ≠ j) : (B).index i a ≠ (B).index j b :=
  fun e => h (congrArg Sigma.fst ((B).indexEquiv.injective e))

private theorem inclusion_mem_unipotent {u : G} (hu : u ∈ (B).unipotentSubgroup 𝕜) :
    P.inclusion N u ∈ (B).unipotentSubgroup (Adeles F) := by
  rw [(B).mem_unipotentSubgroup_iff, (B).mem_parabolic_iff] at hu ⊢
  refine ⟨?_, ?_⟩
  · intro i j a b hji
    have hne := block_index_ne (r := r) (t := t) a b (ne_of_gt hji)
    have he := inclusion_entry_eq_one_entry P u ((B).index i a) ((B).index j b)
      (by simpa only [Units.val_one, Matrix.one_apply, ite_eq_right hne] using hu.1 i j a b hji)
    simpa only [Units.val_one, Matrix.one_apply, ite_eq_right hne] using he
  · intro i a b
    by_cases hab : a = b
    · subst b
      have he := inclusion_entry_eq_one_entry P u ((B).index i a) ((B).index i a)
        (by simpa only [Units.val_one, Matrix.one_apply, ite_eq_left rfl] using hu.2 i a a)
      simpa only [Units.val_one, Matrix.one_apply, ite_eq_left rfl] using he
    · have hne : (B).index i a ≠ (B).index i b :=
        fun he => hab (by simpa using (B).indexEquiv.injective he)
      have he := inclusion_entry_eq_one_entry P u ((B).index i a) ((B).index i b)
        (by simpa only [Units.val_one, Matrix.one_apply, ite_eq_right hab, ite_eq_right hne] using hu.2 i a b)
      simpa only [Units.val_one, Matrix.one_apply, ite_eq_right hab, ite_eq_right hne] using he

private def localDet (m : (B).Levi 𝕜) (i : Fin (B).length) : ℝ :=
  (((normalizedDeterminantAbs 𝕜 ((B).size i) (m i) : ℝ≥0ˣ) : ℝ≥0) : ℝ)

private theorem localDet_pos (m : (B).Levi 𝕜) (i : Fin (B).length) : 0 < localDet m i :=
  NNReal.coe_pos.mpr (Units.zero_lt _)

private theorem coe_determinantNorm_place (m : (B).Levi 𝕜) (i : Fin (B).length) :
    ((determinantNorm F ((B).size i) (placeLevi P m i) : ℝ≥0) : ℝ) = localDet m i := by
  change ((determinantNorm F ((B).size i) (P.inclusion ((B).size i) (m i)) : ℝ≥0) : ℝ) =
    localDet m i
  rw [P.determinantNorm_inclusion, localDet, normalizedDeterminantAbs_apply]

private theorem coe_leviCharacter_place (m : (B).Levi 𝕜) :
    ((leviCharacter F B (placeLevi P m) : ℝ≥0) : ℝ) =
      localDet m (0 : Fin 2) ^ (t + 1) / localDet m (1 : Fin 2) ^ (r + 1) := by
  have he : placeLevi P m = leviOf (placeLevi P m (0 : Fin 2)) (placeLevi P m (1 : Fin 2)) := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [he, leviCharacter_leviOf]
  rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    NNReal.coe_div, NNReal.coe_pow, NNReal.coe_pow]
  exact congrArg₂ (· / ·)
    (congrArg (· ^ (t + 1)) (coe_determinantNorm_place P m (0 : Fin 2)))
    (congrArg (· ^ (r + 1)) (coe_determinantNorm_place P m (1 : Fin 2)))

private theorem log_leviCharacter_place (m : (B).Levi 𝕜) :
    Real.log ((leviCharacter F B (placeLevi P m) : ℝ≥0) : ℝ) =
      ((t + 1 : ℕ) : ℝ) * Real.log (localDet m (0 : Fin 2)) -
        ((r + 1 : ℕ) : ℝ) * Real.log (localDet m (1 : Fin 2)) := by
  rw [coe_leviCharacter_place, Real.log_div (pow_pos (localDet_pos m (0 : Fin 2)) _).ne'
    (pow_pos (localDet_pos m (1 : Fin 2)) _).ne', Real.log_pow, Real.log_pow]

private theorem cpow_localDet (m : (B).Levi 𝕜) (i : Fin (B).length) (z : ℂ) :
    (localDet m i : ℂ) ^ z = Complex.exp (z * (Real.log (localDet m i) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (localDet_pos m i).ne'),
    ← Complex.ofReal_log (localDet_pos m i).le, mul_comm]

private theorem leviPower_place (s : ℂ) (m : (B).Levi 𝕜) :
    leviPower B (placeParameter r t s) m = Complex.exp (s / ((N : ℕ) : ℂ) *
      (Real.log ((leviCharacter F B (placeLevi P m) : ℝ≥0) : ℝ) : ℂ)) := by
  simp only [leviPower, Shahidi.complexPower_apply]
  change (∏ i : Fin 2, (localDet m i : ℂ) ^ placeParameter r t s i) = _
  rw [Fin.prod_univ_two]
  rw [cpow_localDet, cpow_localDet, ← Complex.exp_add, log_leviCharacter_place]
  congr 1
  simp only [placeParameter, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private theorem blockHalfExponent_first :
    blockHalfExponent (B).size (0 : Fin 2) = ((t + 1 : ℕ) : ℝ) / 2 := by
  change blockHalfExponent ![r + 1, t + 1] (0 : Fin 2) = _
  unfold blockHalfExponent
  simp only [Finset.sum_filter, Fin.sum_univ_two, lt_self_iff_false, ite_false, Fin.zero_lt_one,
    ite_true, Fin.not_lt_zero, zero_add, add_zero, Nat.cast_zero, sub_zero]
  rfl

private theorem blockHalfExponent_second :
    blockHalfExponent (B).size (1 : Fin 2) = -((r + 1 : ℕ) : ℝ) / 2 := by
  change blockHalfExponent ![r + 1, t + 1] (1 : Fin 2) = _
  unfold blockHalfExponent
  simp only [Finset.sum_filter, Fin.sum_univ_two, lt_self_iff_false, ite_false, Fin.zero_lt_one,
    ite_true, Fin.not_lt_zero, add_zero, Nat.cast_zero, zero_sub]
  rfl

variable [CompactSpace (AdeleQuotient F)]

omit [CompactSpace (AdeleQuotient F)] in
private theorem inducingCharacter_place (s : ℂ) (m : (B).Levi 𝕜) :
    inducingCharacter B (placeParameter r t s) m = levFactor s (placeLevi P m) := by
  have hδ : (0 : ℝ) < ((leviCharacter F B (placeLevi P m) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (Units.zero_lt _)
  change (∏ i : Fin 2, (localDet m i : ℂ) ^
    (placeParameter r t s i + ((blockHalfExponent (B).size i : ℝ) : ℂ))) = _
  rw [Fin.prod_univ_two, levFactor, coe_leviHalfCharacter, Real.coe_sqrt,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hδ, Complex.ofReal_exp, ← Complex.exp_add]
  rw [cpow_localDet, cpow_localDet, ← Complex.exp_add, blockHalfExponent_first,
    blockHalfExponent_second, log_leviCharacter_place]
  congr 1
  simp only [placeParameter, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

/-- The local blocks obtained from the two realizations in the adelic section. -/
def placeBlocks (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F t) :
    Blocks 𝕜 B :=
  Fin.cons (P.placeBlock T.realization)
    (Fin.cons (P.placeBlock (dualRealization T').realization) finZeroElim)

/-- The restriction of the twisted section with a fixed adelic offset. -/
def placeSection (φ : Gₐ → ℂ) (s : ℂ) (h : Gₐ) : G → ℂ :=
  fun y => twisted φ s (P.inclusion N y * h)

variable {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {φ : AdelicGL F (r + t + 2) → ℂ}

private theorem twisted_parabolic_offset (hφ : IsSection T T' φ) (s : ℂ)
    (M : FullLevi F B) (p : Full F B) (k : Gₐ) :
    twisted φ s ((B).leviEmbedding (Adeles F) M * (p.val * k)) =
      twisted φ s ((B).leviEmbedding (Adeles F) (M * (B).leviProjection (Adeles F) p) * k) := by
  let u : Gₐ := ((B).unipotentPart (Adeles F) p).val.val
  let l := (B).leviEmbedding (Adeles F) M
  have he : l * (p.val * k) =
      (l * u * l⁻¹) * ((B).leviEmbedding (Adeles F) (M * (B).leviProjection (Adeles F) p) * k) := by
    rw [parabolic_eq_unipotent_mul_levi p, map_mul]
    change l * ((u * (B).leviEmbedding (Adeles F) ((B).leviProjection (Adeles F) p)) * k) =
      (l * u * l⁻¹) * ((l * (B).leviEmbedding (Adeles F) ((B).leviProjection (Adeles F) p)) * k)
    group
  rw [he, twisted_unipotent_mul hφ s _ (levi_conj_mem M u (unipotentPart_mem p))]

private theorem slice_product_mem (a : FullLevi F B) (v : T.Space × (dualRealization T').Space) :
    (fun m : (B).Levi 𝕜 =>
      P.realizationSlice T.realization v.1 (a (0 : Fin 2)) (m (0 : Fin 2)) *
        P.realizationSlice (dualRealization T').realization v.2 (a (1 : Fin 2)) (m (1 : Fin 2))) ∈
      leviProduct (placeBlocks P T T') := by
  let v₁ : (placeBlocks P T T' (0 : Fin 2)).space :=
    ⟨P.realizationSlice T.realization v.1 (a (0 : Fin 2)),
      P.realizationSlice_mem_placeBlock T.realization v.1 (a (0 : Fin 2))⟩
  let v₂ : (placeBlocks P T T' (1 : Fin 2)).space :=
    ⟨P.realizationSlice (dualRealization T').realization v.2 (a (1 : Fin 2)),
      P.realizationSlice_mem_placeBlock (dualRealization T').realization v.2 (a (1 : Fin 2))⟩
  let vₗ : ∀ i, (placeBlocks P T T' i).space := Fin.cons v₁ (Fin.cons v₂ finZeroElim)
  refine Submodule.subset_span ⟨vₗ, funext fun m => ?_⟩
  change _ = ∏ i : Fin 2, (vₗ i : Langlands.GeneralLinear ((B).size i) 𝕜 → ℂ) (m i)
  rw [Fin.prod_univ_two]
  rfl

private theorem slice_placeSection_mem (hφ : IsSection T T' φ) (s : ℂ) (h : Gₐ) (g : G) :
    slice B (placeParameter r t s) (placeSection P φ s h) g ∈ leviProduct (placeBlocks P T T') := by
  obtain ⟨p, k, hk, hpk⟩ := exists_parabolic_factor' F r t (P.inclusion N g * h)
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := ℂ)).mp (hφ.2.2.2.2 ⟨k, hk⟩)
  have hsum : IsSliceSum T T' φ k c.support c Prod.fst Prod.snd := by
    intro a
    simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hc a).symm
  let a := (B).leviProjection (Adeles F) p
  let f (v : T.Space × (dualRealization T').Space) : (B).Levi 𝕜 → ℂ := fun m =>
    P.realizationSlice T.realization v.1 (a (0 : Fin 2)) (m (0 : Fin 2)) *
      P.realizationSlice (dualRealization T').realization v.2 (a (1 : Fin 2)) (m (1 : Fin 2))
  have he : slice B (placeParameter r t s) (placeSection P φ s h) g =
      levFactor s a • ∑ v ∈ c.support, c v • f v := by
    funext m
    change (inducingCharacter B (placeParameter r t s) m)⁻¹ *
      twisted φ s (P.inclusion N ((B).leviEmbedding 𝕜 m * g) * h) = _
    let M := placeLevi P m
    have harg : P.inclusion N ((B).leviEmbedding 𝕜 m * g) * h =
        (B).leviEmbedding (Adeles F) M * (p.val * k) := by
      rw [map_mul, mul_assoc]
      exact congrArg₂ (· * ·) (inclusion_leviEmbedding P m) hpk.symm
    have hoffset : twisted φ s ((B).leviEmbedding (Adeles F) M * (p.val * k)) =
        levFactor s (M * a) * ∑ v ∈ c.support, c v * f v m := by
      exact (twisted_parabolic_offset hφ s M p k).trans (twisted_levi_mul s hk hsum (M * a))
    have hn : levFactor s M ≠ 0 :=
      mul_ne_zero (Units.ne_zero _) (Complex.exp_ne_zero _)
    have hcancel (x y z : ℂ) (hx : x ≠ 0) : x⁻¹ * ((x * y) * z) = y * z := by
      rw [mul_assoc x y z, ← mul_assoc x⁻¹ x (y * z), inv_mul_cancel₀ hx, one_mul]
    rw [harg, hoffset, inducingCharacter_place P s m, levFactor_mul s M a]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact hcancel _ _ _ hn
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun v _ =>
    Submodule.smul_mem _ _ (slice_product_mem P a v))

private theorem placeSection_covariant (hφ : IsSection T T' φ) (s : ℂ) (h : Gₐ) :
    placeSection P φ s h ∈ covariantFunctions (placeBlocks P T T') (placeParameter r t s) := by
  refine ⟨fun u hu g => ?_, slice_placeSection_mem P hφ s h⟩
  change twisted φ s (P.inclusion N (u * g) * h) = twisted φ s (P.inclusion N g * h)
  rw [map_mul, mul_assoc, twisted_unipotent_mul hφ s _ (inclusion_mem_unipotent P hu)]

omit [CompactSpace (AdeleQuotient F)] in
private theorem heightPower_parabolic_mul (s : ℂ) (p : Full F B) (g : Gₐ) :
    heightPower F r t s (p.val * g) = Complex.exp (s / ((N : ℕ) : ℂ) *
      (Real.log ((parabolicCharacter F B p : ℝ≥0) : ℝ) : ℂ)) * heightPower F r t s g := by
  obtain ⟨q, k, hk, hq⟩ := exists_parabolic_factor' F r t g
  have hpq : (p * q).val * k = p.val * g := by rw [Subgroup.coe_mul, mul_assoc, hq]
  have hp : (0 : ℝ) < ((parabolicCharacter F B p : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (Units.zero_lt _)
  have hq₀ : (0 : ℝ) < ((parabolicCharacter F B q : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (Units.zero_lt _)
  rw [heightPower_eq s (p * q) hk hpq, heightPower_eq s q hk hq, map_mul, Units.val_mul,
    NNReal.coe_mul, Real.log_mul hp.ne' hq₀.ne', Complex.ofReal_add, mul_add, Complex.exp_add]

omit [CompactSpace (AdeleQuotient F)] in
private theorem heightPower_place (s : ℂ) {h : Gₐ} (hh : P.component h = 1) (y : G) :
    heightPower F r t s (P.inclusion N y * h) =
      heightPower F r t s h * (blockFlatWeight 𝕜 B).toFun (placeParameter r t s) y := by
  obtain ⟨u, m, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact («B» := B) y
  have he : P.inclusion N (u.val * (B).leviEmbedding 𝕜 m * k.val) * h =
      P.inclusion N u.val * ((B).leviEmbedding (Adeles F) (placeLevi P m) *
        (h * P.inclusion N k.val)) := by
    simp only [map_mul, inclusion_leviEmbedding, mul_assoc, (P.commute_inclusion hh k.val).eq]
  rw [he, heightPower_unipotent_mul s _ _ (inclusion_mem_unipotent P u.2)]
  have hp := heightPower_parabolic_mul s ((B).leviInParabolic (Adeles F) (placeLevi P m))
    (h * P.inclusion N k.val)
  rw [parabolicCharacter_section] at hp
  change heightPower F r t s ((B).leviEmbedding (Adeles F) (placeLevi P m) *
    (h * P.inclusion N k.val)) = _ at hp
  rw [hp, heightPower_mul_compact s h _ (P.inclusion_mem_standardCompact k.2),
    (blockFlatWeight 𝕜 B).toFun_iwasawa, leviPower_place P, mul_comm]

private theorem smooth_section_offset (hφ : IsSection T T' φ) (h : Gₐ) :
    ContMDiff (matrixModel 𝕜 N) 𝓘(ℝ, ℂ) ∞ (fun y : G => φ (P.inclusion N y * h)) := by
  let φb : ArchimedeanGL.SmoothFunctions F N :=
    ⟨_, hφ.1 (AdelicGL.finite F N h)⟩
  let f := ArchimedeanGL.smoothRightAction F N (AdelicGL.infinite F N h) φb
  have he : (fun y : G => φ (P.inclusion N y * h)) =
      fun y : G => f.val ((archimedeanGLCoordinates F N).symm (P.mixedInclusion N y)) := by
    funext y
    change φ (P.inclusion N y * h) =
      φ (AdelicGL.pair F N
        ((archimedeanGLCoordinates F N).symm (P.mixedInclusion N y) * AdelicGL.infinite F N h)
        (AdelicGL.finite F N h))
    congr 1
    apply AdelicGL.ext_infinite_finite F N
    · rw [map_mul, AdelicGL.infinite_pair,
        ← P.coordinates_infinite_inclusion y, ContinuousMulEquiv.symm_apply_apply]
    · rw [map_mul, P.finite_inclusion, one_mul, AdelicGL.finite_pair]
  rw [he]
  exact f.property.comp (P.contMDiff_mixedInclusion (n := N))

private theorem smooth_placeSection (hφ : IsSection T T' φ) (s : ℂ) {h : Gₐ}
    (hh : P.component h = 1) : ContMDiff (matrixModel 𝕜 N) 𝓘(ℝ, ℂ) ∞ (placeSection P φ s h) := by
  have he : placeSection P φ s h = fun y =>
      φ (P.inclusion N y * h) *
        (heightPower F r t s h * (blockFlatWeight 𝕜 B).toFun (placeParameter r t s) y) := by
    funext y
    rw [placeSection, twisted, heightPower_place P s hh]
  rw [he]
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
    ((smooth_section_offset P hφ h).prodMk_space
      ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
        (contMDiff_const.prodMk_space ((blockFlatWeight 𝕜 B).smooth_toFun (placeParameter r t s)))))

private theorem finiteDimensional_compact_translates (hφ : IsSection T T' φ) (s : ℂ) {h : Gₐ}
    (hh : P.component h = 1) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact 𝕜 N =>
      Whittaker.rightTranslation ℂ G (k : G) (placeSection P φ s h))) := by
  let restriction : (Gₐ → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun f y => f (P.inclusion N y * h) * heightPower F r t s (P.inclusion N y * h)
      map_add' := fun f g => funext fun y => add_mul _ _ _
      map_smul' := fun c f => funext fun y => mul_assoc _ _ _ }
  let V := Submodule.span ℂ (Set.range (fun k : standardCompact F N => fun g => φ (g * k.val)))
  let _ : FiniteDimensional ℂ V := hφ.2.2.1
  have hle : Submodule.span ℂ (Set.range fun k : unitaryCompact 𝕜 N =>
      Whittaker.rightTranslation ℂ G (k : G) (placeSection P φ s h)) ≤ V.map restriction := by
    refine Submodule.span_le.2 ?_
    rintro f ⟨k, rfl⟩
    refine ⟨fun g => φ (g * P.inclusion N k.val), Submodule.subset_span
      ⟨⟨P.inclusion N k.val, P.inclusion_mem_standardCompact k.2⟩, rfl⟩, funext fun y => ?_⟩
    change φ ((P.inclusion N y * h) * P.inclusion N k.val) *
      heightPower F r t s (P.inclusion N y * h) =
        φ (P.inclusion N (y * k.val) * h) * heightPower F r t s (P.inclusion N (y * k.val) * h)
    have he : P.inclusion N (y * k.val) * h = (P.inclusion N y * h) * P.inclusion N k.val := by
      rw [map_mul, mul_assoc, (P.commute_inclusion hh k.val).eq, ← mul_assoc]
    rw [he, heightPower_mul_compact s _ _ (P.inclusion_mem_standardCompact k.2)]
  exact Submodule.finiteDimensional_of_le hle

/-- Every restriction with identity component at the indicated place is a compact-finite
section of the local normalized induction. -/
def PlaceSectionInducedKFinite : Prop :=
  ∀ (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F t)
    (φ : Gₐ → ℂ), IsSection T T' φ → ∀ (s : ℂ) (h : Gₐ), P.component h = 1 →
      placeSection P φ s h ∈ inducedKFinite (placeBlocks P T T') (placeParameter r t s)

theorem placeSection_mem_inducedKFinite : PlaceSectionInducedKFinite (r := r) (t := t) P := by
  intro T T' φ hφ s h hh
  apply mem_inducedKFinite_of_compactTranslates (π := placeBlocks P T T') (s := placeParameter r t s)
    (smooth_placeSection P hφ s hh) (finiteDimensional_compact_translates P hφ s hh)
  intro k _
  have he : Whittaker.rightTranslation ℂ G k (placeSection P φ s h) =
      placeSection P φ s (P.inclusion N k * h) := by
    funext y
    change twisted φ s (P.inclusion N (y * k) * h) =
      twisted φ s (P.inclusion N y * (P.inclusion N k * h))
    rw [map_mul, mul_assoc]
  rw [he]
  exact placeSection_covariant P hφ s _

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanSection
