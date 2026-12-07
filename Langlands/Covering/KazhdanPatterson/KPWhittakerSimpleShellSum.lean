import Langlands.Covering.KazhdanPatterson.KPTameShellCutoff
import Langlands.Covering.KazhdanPatterson.KPWhittakerShellFunction
import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleMatrix

/-! # The cutoff integral of a simple intertwiner as a sum of shell integrals -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open MeasureTheory IsLocalRing
open scoped NNReal ValuativeRel

attribute [local instance] trivialCoefficientAction

universe u

section Hensel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- If `|n| = 1`, every principal unit `1 + x` (`ord x > 0`) is an `n`-th power. -/
theorem exists_pow_eq_one_add {n : ℕ}
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1) {x : F}
    (hx : 0 < FML.ord F x) : ∃ y : F, y ^ n = 1 + x := by
  -- The valuation ring is Henselian, by Hensel's lemma for the complete ring `𝒪[F]`.
  have : HenselianLocalRing 𝒪[F] := by
    let := IsTopologicalAddGroup.rightUniformSpace F
    have := isUniformAddGroup_of_addCommGroup («G» := F)
    exact ⟨fun f hf a ha hder =>
      HenselianRing.is_henselian f hf a ha (hder.map (Ideal.Quotient.mk (maximalIdeal 𝒪[F])))⟩
  have hxO : x ∈ 𝒪[F] := (FML.ord_nonneg_iff_mem_integer F x).mp hx.le
  have h1xO : 1 + x ∈ 𝒪[F] := add_mem (one_mem _) hxO
  let z : 𝒪[F] := ⟨1 + x, h1xO⟩
  have hz : z - 1 ∈ maximalIdeal 𝒪[F] := by
    have hzx : z - 1 = ⟨x, hxO⟩ := Subtype.ext (by simp [z])
    rw [hzx, FML.mem_maximalIdeal_iff_ord_pos]
    exact hx
  have hn0 : (n : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at hn1
    exact zero_ne_one hn1
  have hnU : IsUnit ((n : ℕ) : 𝒪[F]) := by
    apply notMem_maximalIdeal.mp
    rw [FML.mem_maximalIdeal_iff_ord_pos]
    intro hpos
    have hc : (((n : ℕ) : 𝒪[F]) : F) = (n : F) := by simp
    rw [hc] at hpos
    obtain ⟨m, hm⟩ := exists_ord_eq_of_ne_zero hn0
    rw [hm] at hpos
    have hm0 : 0 < m := by exact_mod_cast hpos
    have h1 := LocalField.residueNormalizedAbsoluteValue_of_ord_eq F hm
    rw [hn1] at h1
    have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
      exact_mod_cast LocalField.residueCardinality_gt_one F
    have h2 : (LocalField.residueCardinality F : ℝ) ^ (-m) < 1 :=
      zpow_lt_one_of_neg₀ hq (by omega)
    exact absurd h1 h2.ne'
  have hd₀ : n ≠ 0 := by
    rintro rfl
    exact hn0 Nat.cast_zero
  obtain ⟨y, hy, -⟩ := HenselianLocalRing.is_henselian (Polynomial.X ^ n - Polynomial.C z)
    (Polynomial.monic_X_pow_sub_C z hd₀) 1 (by simpa using neg_mem hz) (by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, mul_one]
      exact hnU)
  have hyz : y ^ n = z := by simpa [Polynomial.IsRoot, sub_eq_zero] using hy
  exact ⟨(y : F), congrArg Subtype.val hyz⟩

end Hensel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

section RootPreimage

variable (σ D) in
theorem kpWhittakerSimpleRoot_zero (i : Fin r) : kpWhittakerSimpleRoot σ D hn i 0 = 1 := by
  have h := kpWhittakerSimpleRoot_add σ D hn i 0 0
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

variable (σ D) in
theorem kpWhittakerSimpleRoot_neg (i : Fin r) (a : F) :
    kpWhittakerSimpleRoot σ D hn i (-a) = (kpWhittakerSimpleRoot σ D hn i a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← kpWhittakerSimpleRoot_add, add_neg_cancel, kpWhittakerSimpleRoot_zero]

variable (σ D) in
/-- The additive subgroup of the `a ∈ F` whose simple root element `u_i(a)` lies in `K`. -/
def kpSimpleRootPreimage (i : Fin r) (K : Subgroup (kpWhittakerSubgroup σ D hn)) :
    AddSubgroup F where
  carrier := {a | kpWhittakerSimpleRoot σ D hn i a ∈ K}
  add_mem' {a b} ha hb := by
    change kpWhittakerSimpleRoot σ D hn i (a + b) ∈ K
    rw [kpWhittakerSimpleRoot_add]
    exact K.mul_mem ha hb
  zero_mem' := by
    change kpWhittakerSimpleRoot σ D hn i 0 ∈ K
    rw [kpWhittakerSimpleRoot_zero]
    exact K.one_mem
  neg_mem' {a} ha := by
    change kpWhittakerSimpleRoot σ D hn i (-a) ∈ K
    rw [kpWhittakerSimpleRoot_neg]
    exact K.inv_mem ha

theorem mem_kpSimpleRootPreimage {i : Fin r} {K : Subgroup (kpWhittakerSubgroup σ D hn)}
    {a : F} : a ∈ kpSimpleRootPreimage σ D hn i K ↔ kpWhittakerSimpleRoot σ D hn i a ∈ K :=
  Iff.rfl

variable (σ D) in
/-- The sum of the first superdiagonal entries of `u_i(a)` is `a`. -/
theorem superdiagonalSum_kpWhittakerSimpleRoot (i : Fin r) (a : F) :
    ∑ j : Fin r, (projection σ (kpWhittakerSimpleRoot σ D hn i a : σ.Extension)).val
      j.castSucc j.succ = a := by
  rw [kpWhittakerSimpleRoot_coe, projection_kpTransvectionPowerLift σ hn]
  rw [Finset.sum_eq_single i]
  · change Matrix.transvection i.castSucc i.succ a i.castSucc i.succ = a
    simp [Matrix.transvection, Matrix.add_apply, (Fin.castSucc_lt_succ (i := i)).ne]
  · intro j _ hji
    have hne : i.castSucc ≠ j.castSucc := fun h =>
      hji (Fin.castSucc_injective r h).symm
    change Matrix.transvection i.castSucc i.succ a j.castSucc j.succ = 0
    simp [Matrix.transvection, Matrix.add_apply, hne,
      (Fin.castSucc_lt_succ (i := j)).ne]
  · simp

variable (σ D) in
/-- For a compact subgroup `K` of the Whittaker subgroup, the root coordinates of the simple root
elements in `K` lie in a lattice. -/
theorem exists_kpSimpleRootPreimage_subset_lattice (i : Fin r)
    (K : Subgroup (kpWhittakerSubgroup σ D hn)) :
    letI := D.topology
    IsCompact (K : Set (kpWhittakerSubgroup σ D hn)) →
      ∃ N : ℤ, (kpSimpleRootPreimage σ D hn i K : Set F) ⊆ FML.lattice F (-N) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro hK
  let E : kpWhittakerSubgroup σ D hn → F := fun u =>
    ∑ j : Fin r, (projection σ (u : σ.Extension)).val j.castSucc j.succ
  have hE : Continuous E :=
    continuous_toAdd.comp (GeneralLinear.UpperUnipotent.superdiagonalSumContinuous.continuous.comp
      (continuous_kpWhittakerProjection σ D hn))
  obtain ⟨N, hN⟩ := exists_subset_lattice_of_isCompact (hK.image hE)
  refine ⟨N, fun a ha => hN ⟨_, ha, ?_⟩⟩
  exact superdiagonalSum_kpWhittakerSimpleRoot σ D hn i a

end RootPreimage

section ShellFunction

variable (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin r) {g : σ.Extension}
  (hg : projection σ g = permutation (r + 1) F (simpleSwap i))

/-- The shell function of a simple intertwiner on units: the torus evaluation at `b'` of the
inducing representation at the covered diagonal factor `γ_t`. -/
def kpSimpleShellUnits (b : T̃) (v : P.torusRepresentation.obj.obj) (t : Fˣ) : ℂ :=
  ((P.torusEvaluation (torusPermutationConj σ hg b)).comp
    (kpBorelInducing σ D hn ε P.torusRepresentation
      (kpSimpleWhittakerGaussFactor σ hn i g hg t))) v

open Classical in
/-- The shell function of a simple intertwiner: the integrand of
`kpSimpleWhittakerCutoffIntegral` without the character and the cutoff, extended by `0` at
`t = 0`. -/
def kpSimpleShellFunction (b : T̃) (v : P.torusRepresentation.obj.obj) (t : F) : ℂ :=
  if ht : t = 0 then 0 else kpSimpleShellUnits hn P i hg b v (Units.mk0 t ht)

theorem kpSimpleShellFunction_of_ne_zero (b : T̃) (v : P.torusRepresentation.obj.obj) {t : F}
    (ht : t ≠ 0) :
    kpSimpleShellFunction hn P i hg b v t = kpSimpleShellUnits hn P i hg b v (Units.mk0 t ht) :=
  dite_eq_right ht

theorem kpSimpleShellFunction_units (b : T̃) (v : P.torusRepresentation.obj.obj) (t : Fˣ) :
    kpSimpleShellFunction hn P i hg b v (t : F) = kpSimpleShellUnits hn P i hg b v t := by
  have ht : (t : F) ≠ 0 := t.ne_zero
  have h : kpSimpleShellFunction hn P i hg b v (t : F) =
      kpSimpleShellUnits hn P i hg b v (Units.mk0 (t : F) ht) := by
    rw [kpSimpleShellFunction, dite_eq_right ht]
  exact h.trans (congrArg (kpSimpleShellUnits hn P i hg b v) (Units.mk0_val t ht))

/-- On a unit `t`, the shell function is `|t|⁻¹` times the torus evaluation of the right
translate of `v` by `γ_t`. -/
theorem kpSimpleShellUnits_eq (b : T̃) (t : Fˣ) :
    letI := D.topology
    ∀ v : P.torusRepresentation.obj.obj,
      kpSimpleShellUnits hn P i hg b v t =
        (((LocalFieldData.ofInstances F).normalizedAbsUnits t⁻¹ : ℝ≥0) : ℂ) *
          P.torusEvaluation (torusPermutationConj σ hg b)
            (P.torusRepresentation.obj.representation (kpSimpleGaussTorus hn i hg t) v) :=
  fun v => KPPrincipalSeriesCharacter.torusEvaluation_kpBorelInducing_gaussFactor hn P hg
    (torusPermutationConj σ hg b) t v

/-- The torus evaluations are linear. -/
theorem torusEvaluation_smul (b : T̃) :
    letI := D.topology
    ∀ (c : ℂ) (w : P.torusRepresentation.obj.obj),
      P.torusEvaluation b (c • w) = c * P.torusEvaluation b w :=
  fun _ _ => rfl

set_option maxHeartbeats 1000000 in
/-- **Power law of the shell function.** `Φ(yⁿ t) = χ(y) |y|^{-n} Φ(t)`, where `χ` is the root
power character of the central character at the root `(i + 1, i)`. -/
theorem kpSimpleShellUnits_pow_mul (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (b : T̃) (v : P.torusRepresentation.obj.obj) (y t : Fˣ) :
    kpSimpleShellUnits hn P i hg b v (y ^ n * t) =
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) *
        ((((LocalFieldData.ofInstances F).normalizedAbsUnits (y ^ n)⁻¹ : ℝ≥0) : ℝ) : ℂ) *
          kpSimpleShellUnits hn P i hg b v t := by
  let : TopologicalSpace σ.Extension := D.topology
  let N := (LocalFieldData.ofInstances F).normalizedAbsUnits
  let ev := P.torusEvaluation (torusPermutationConj σ hg b)
  let ρ := P.torusRepresentation.obj.representation
  let χ := kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc
  have h1 : kpSimpleShellUnits hn P i hg b v (y ^ n * t) =
      (((N (y ^ n * t)⁻¹ : ℝ≥0) : ℝ) : ℂ) * ev (ρ (kpSimpleGaussTorus hn i hg (y ^ n * t)) v) :=
    kpSimpleShellUnits_eq hn P i hg b (y ^ n * t) v
  have h2 : kpSimpleShellUnits hn P i hg b v t =
      (((N t⁻¹ : ℝ≥0) : ℝ) : ℂ) * ev (ρ (kpSimpleGaussTorus hn i hg t) v) :=
    kpSimpleShellUnits_eq hn P i hg b t v
  have hpow : ρ (kpSimpleGaussTorus hn i hg (y ^ n * t)) v =
      (χ y : ℂ) • ρ (kpSimpleGaussTorus hn i hg t) v :=
    KPPrincipalSeriesCharacter.representation_kpSimpleGaussTorus_pow_mul hn P hg H c hA hσ y t v
  have h3 : ev (ρ (kpSimpleGaussTorus hn i hg (y ^ n * t)) v) =
      (χ y : ℂ) * ev (ρ (kpSimpleGaussTorus hn i hg t) v) := by
    exact (congrArg ev hpow).trans (torusEvaluation_smul P _ _ _)
  have h4 : (((N (y ^ n * t)⁻¹ : ℝ≥0) : ℝ) : ℂ) =
      (((N (y ^ n)⁻¹ : ℝ≥0) : ℝ) : ℂ) * (((N t⁻¹ : ℝ≥0) : ℝ) : ℂ) := by
    rw [mul_inv, map_mul, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul]
  rw [h1, h2, h3, h4]
  ring

/-- **Power law of the shell function on `F`.** For `t ≠ 0`,
`Φ(yⁿ t) = χ(y) |yⁿ|⁻¹ Φ(t)`. -/
theorem kpSimpleShellFunction_pow_mul (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (b : T̃) (v : P.torusRepresentation.obj.obj) (y : Fˣ) {t : F} (ht : t ≠ 0) :
    kpSimpleShellFunction hn P i hg b v ((y : F) ^ n * t) =
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) *
        ((BaseChange.residueAbsoluteNNReal F ((y : F) ^ n) : ℝ) : ℂ)⁻¹ *
          kpSimpleShellFunction hn P i hg b v t := by
  let tu := Units.mk0 t ht
  have h1 : (y : F) ^ n * t = ((y ^ n * tu : Fˣ) : F) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
  have h2 : kpSimpleShellFunction hn P i hg b v t = kpSimpleShellUnits hn P i hg b v tu :=
    kpSimpleShellFunction_units hn P i hg b v tu
  have hN : ((((LocalFieldData.ofInstances F).normalizedAbsUnits (y ^ n)⁻¹ : ℝ≥0) : ℝ) : ℂ) =
      ((BaseChange.residueAbsoluteNNReal F ((y : F) ^ n) : ℝ) : ℂ)⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val, normalizedAbsUnits_val, Units.val_pow_eq_pow_val,
      NNReal.coe_inv, Complex.ofReal_inv]
  rw [h1, kpSimpleShellFunction_units, kpSimpleShellUnits_pow_mul hn P i hg H c hA hσ b v y tu,
    hN, h2]

/-- **Invariance of the shell function under principal units.** If `|n| = 1` and the root power
character `χ` is trivial on the units of absolute value one, then `Φ((1 + x) t) = Φ(t)` for
`ord x ≥ 1` and `t ≠ 0`. -/
theorem kpSimpleShellFunction_one_add_mul (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (b : T̃) (v : P.torusRepresentation.obj.obj) {x : F} (hx : x ∈ FML.lattice F 1) {t : F}
    (ht : t ≠ 0) :
    kpSimpleShellFunction hn P i hg b v ((1 + x) * t) = kpSimpleShellFunction hn P i hg b v t := by
  have hx1 : ((1 : ℤ) : WithTop ℤ) ≤ FML.ord F x := hx
  have hx0 : 0 < FML.ord F x := lt_of_lt_of_le (by exact_mod_cast zero_lt_one) hx1
  obtain ⟨y, hy⟩ := exists_pow_eq_one_add hn1 hx0
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have h1x : (1 + x) ≠ 0 := by
    intro h
    have h' := ord_one_add_eq_zero hx0
    rw [h, FML.ord_zero] at h'
    exact WithTop.top_ne_coe h'
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hy
    exact h1x hy.symm
  let yu := Units.mk0 y hy0
  have hRn : BaseChange.residueAbsoluteNNReal F (y ^ n) = 1 := by
    rw [hy]
    exact residueAbsoluteNNReal_one_add hx0
  have hR : BaseChange.residueAbsoluteNNReal F y = 1 := by
    rw [map_pow] at hRn
    exact (pow_eq_one_iff_of_nonneg zero_le hn0).mp hRn
  have hχ : (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc yu : ℂ) = 1 :=
    hχ1 yu (congrArg (fun z : ℝ≥0 => (z : ℝ)) hR)
  have h := kpSimpleShellFunction_pow_mul hn P i hg H c hA hσ b v yu ht
  have hyu : (yu : F) = y := Units.val_mk0 hy0
  rw [hyu, hy, hχ, residueAbsoluteNNReal_one_add hx0] at h
  rw [h, NNReal.coe_one, Complex.ofReal_one, inv_one, one_mul, one_mul]

/-- **Scaling law of the shell function.** For `π` of order one and `a = π^{-n}`,
`Φ(a t) = χ(π⁻¹) |a|⁻¹ Φ(t)` for `t ≠ 0`. -/
theorem kpSimpleShellFunction_uniformizer_mul (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (b : T̃) (v : P.torusRepresentation.obj.obj) (π : Fˣ) {t : F} (ht : t ≠ 0) :
    kpSimpleShellFunction hn P i hg b v (((π⁻¹ ^ n : Fˣ) : F) * t) =
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc π⁻¹ : ℂ) *
        ((BaseChange.residueAbsoluteNNReal F ((π⁻¹ ^ n : Fˣ) : F) : ℝ) : ℂ)⁻¹ *
          kpSimpleShellFunction hn P i hg b v t := by
  rw [Units.val_pow_eq_pow_val]
  exact kpSimpleShellFunction_pow_mul hn P i hg H c hA hσ b v π⁻¹ ht

end ShellFunction

/-- For an exceptional central character, the root power character at a negative simple root
`(i + 1, i)` is the inverse of the absolute value. -/
theorem kpRootPowerCharacter_succ_castSucc_of_exceptional (P : KPPrincipalSeriesCharacter σ D ε)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter) (i : Fin r) :
    kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc =
      kpAbsoluteValueCharacter F ^ (-((1 : ℕ) : ℤ)) := by
  rw [kpRootPowerCharacter_exceptional σ H c hA hσ _ hP]
  congr 1
  rw [Fin.val_castSucc, Fin.val_succ]
  push_cast
  ring

section ShellSum

variable (P : KPPrincipalSeriesCharacter σ D ε) (ψ : UnitaryAdditiveCharacter F) (i : Fin r)
  {g : σ.Extension} (hg : projection σ g = permutation (r + 1) F (simpleSwap i))

/-- The cutoff integral of a simple intertwiner is the integral of `ψ(t⁻¹) Φ(t)` over the cutoff
region `invCutoff S` of the additive subgroup `S` of root coordinates `a` with `u(a) ∈ K'`. -/
theorem kpSimpleWhittakerCutoffIntegral_eq_integral_indicator (μF : @Measure F (borel F))
    (b : T̃) (K' : Subgroup (kpWhittakerSubgroup σ D hn)) (v : P.torusRepresentation.obj.obj) :
    letI : MeasurableSpace F := borel F
    kpSimpleWhittakerCutoffIntegral hn P ψ i hg μF b (K' : Set (kpWhittakerSubgroup σ D hn)) v =
      ∫ t, (invCutoff (kpSimpleRootPreimage σ D hn i.rev K')).indicator
        (fun t => ψ.complex t⁻¹ * kpSimpleShellFunction hn P i hg b v t) t ∂μF := by
  let : MeasurableSpace F := borel F
  unfold kpSimpleWhittakerCutoffIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases ht : t = 0
  · rw [dite_eq_left ht, Set.indicator_of_notMem (fun h => (mem_invCutoff.mp h).1 ht)]
  · rw [dite_eq_right ht]
    by_cases hm : kpWhittakerSimpleRoot σ D hn i.rev t⁻¹ ∈ K'
    · have hm' : t ∈ invCutoff (kpSimpleRootPreimage σ D hn i.rev K') :=
        mem_invCutoff.mpr ⟨ht, (mem_kpSimpleRootPreimage hn).mpr hm⟩
      rw [Set.indicator_of_mem (show kpWhittakerSimpleRoot σ D hn i.rev t⁻¹ ∈
        (K' : Set (kpWhittakerSubgroup σ D hn)) from hm), Set.indicator_of_mem hm']
      exact congrArg (ψ.complex t⁻¹ * ·)
        (kpSimpleShellFunction_of_ne_zero hn P i hg b v ht).symm
    · have hm' : t ∉ invCutoff (kpSimpleRootPreimage σ D hn i.rev K') :=
        fun h => hm ((mem_kpSimpleRootPreimage hn).mp (mem_invCutoff.mp h).2)
      rw [Set.indicator_of_notMem (show kpWhittakerSimpleRoot σ D hn i.rev t⁻¹ ∉
        (K' : Set (kpWhittakerSubgroup σ D hn)) from hm), Set.indicator_of_notMem hm']

/-- The order of `π^{-n}` for `π` of order one. -/
theorem ord_inv_pow_of_ord_eq_one {π : Fˣ} (hπ : FML.ord F (π : F) = 1) (m : ℕ) :
    FML.ord F ((π⁻¹ ^ m : Fˣ) : F) = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
  have hπ' : FML.ord F (π : F) = ((1 : ℤ) : WithTop ℤ) := hπ
  rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, AddValuation.map_pow,
    ord_inv_of_eq hπ', ← WithTop.coe_nsmul, smul_neg, nsmul_eq_mul, mul_one]

/-- **The cutoff integral of a simple intertwiner as a sum of shell integrals.** Suppose
`|n| = 1`, the additive character `ψ` has conductor the valuation ring, and the root power
character `χ` of the central character at the root `(i + 1, i)` is trivial on the units of
absolute value one with `‖χ(π⁻¹)‖ < 1` for some `π` of order one. If the compact subgroup `K'`
contains the root elements `u(a)` with `ord a ≥ -1`, then the cutoff integral is the integral of
`ψ(t⁻¹) Φ(t)` over the shell of order `1` plus `(1 - χ(π⁻¹))⁻¹` times the integrals over the
shells of orders `0, -1, …, -(n - 1)`. -/
theorem kpSimpleWhittakerCutoffIntegral_eq_shellSum (μF : @Measure F (borel F))
    (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (hχπ : ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc π⁻¹ : ℂ)‖ < 1)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1)
    (b : T̃) (K' : Subgroup (kpWhittakerSubgroup σ D hn))
    (hK' : letI := D.topology; IsCompact (K' : Set (kpWhittakerSubgroup σ D hn)))
    (hK'1 : ∀ a ∈ FML.lattice F (-1), kpWhittakerSimpleRoot σ D hn i.rev a ∈ K')
    (v : P.torusRepresentation.obj.obj) :
    letI : MeasurableSpace F := borel F
    kpSimpleWhittakerCutoffIntegral hn P ψ i hg μF b (K' : Set (kpWhittakerSubgroup σ D hn)) v =
      ∫ t in ordShell 1, ψ.complex t⁻¹ * kpSimpleShellFunction hn P i hg b v t ∂μF +
        (1 - (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc π⁻¹ : ℂ))⁻¹ *
          ∑ j : Fin n, ∫ t in ordShell (-((j : ℕ) : ℤ)),
            ψ.complex t⁻¹ * kpSimpleShellFunction hn P i hg b v t ∂μF := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : μF.IsAddHaarMeasure := hμF
  have hex := exists_kpSimpleRootPreimage_subset_lattice σ D hn i.rev K' hK'
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by rw [h, Nat.cast_zero]))
  refine (kpSimpleWhittakerCutoffIntegral_eq_integral_indicator hn P ψ i hg μF b K' v).trans ?_
  exact integral_indicator_inv_mem_eq_add_geometric μF ψ.complex ψ.continuous_complex hψ0 hy hψy
    (kpSimpleRootPreimage σ D hn i.rev K') (fun a ha => hK'1 a ha) hex.choose_spec _
    (fun x hx t ht => kpSimpleShellFunction_one_add_mul hn P i hg H c hA hσ hn1 hχ1 b v hx ht)
    hn0 (Units.ne_zero _) (ord_inv_pow_of_ord_eq_one hπ n) hχπ
    (fun k _ t ht => kpSimpleShellFunction_uniformizer_mul hn P i hg H c hA hσ b v π
      (ne_zero_of_mem_ordShell ht))

/-- **Shell sum for a negative power of the absolute value.** If the root power character at
`(i + 1, i)` is `|·|^{-k}` with `k > 0` (for an exceptional character, `k = 1`), the geometric
factor is `(1 - q^{-k})⁻¹`, `q` the residue cardinality. -/
theorem kpSimpleWhittakerCutoffIntegral_eq_shellSum_of_eq_zpow (μF : @Measure F (borel F))
    (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1) {k : ℕ} (hk : 0 < k)
    (hχ : kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc =
      kpAbsoluteValueCharacter F ^ (-(k : ℤ)))
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1)
    (b : T̃) (K' : Subgroup (kpWhittakerSubgroup σ D hn))
    (hK' : letI := D.topology; IsCompact (K' : Set (kpWhittakerSubgroup σ D hn)))
    (hK'1 : ∀ a ∈ FML.lattice F (-1), kpWhittakerSimpleRoot σ D hn i.rev a ∈ K')
    (v : P.torusRepresentation.obj.obj) :
    letI : MeasurableSpace F := borel F
    kpSimpleWhittakerCutoffIntegral hn P ψ i hg μF b (K' : Set (kpWhittakerSubgroup σ D hn)) v =
      ∫ t in ordShell 1, ψ.complex t⁻¹ * kpSimpleShellFunction hn P i hg b v t ∂μF +
        (1 - ((LocalField.residueCardinality F : ℂ)⁻¹) ^ k)⁻¹ *
          ∑ j : Fin n, ∫ t in ordShell (-((j : ℕ) : ℤ)),
            ψ.complex t⁻¹ * kpSimpleShellFunction hn P i hg b v t ∂μF := by
  let χ := kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc
  let π : Fˣ := Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)
  have hπ : FML.ord F (π : F) = 1 := LocalField.ord_uniformizer F
  have hχu : ∀ u : Fˣ, (χ u : ℂ) =
      ((LocalField.residueNormalizedAbsoluteValue F (u : F) : ℝ) : ℂ) ^ (-(k : ℤ)) := by
    intro u
    change ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc u : ℂˣ) : ℂ) = _
    rw [hχ, MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, kpAbsoluteValueCharacter_apply]
  have hχ1 : ∀ u : Fˣ, LocalField.residueNormalizedAbsoluteValue F (u : F) = 1 →
      (χ u : ℂ) = 1 := by
    intro u hu
    rw [hχu, hu, Complex.ofReal_one, one_zpow]
  have hRπ : LocalField.residueNormalizedAbsoluteValue F ((π⁻¹ : Fˣ) : F) =
      (LocalField.residueCardinality F : ℝ) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀,
      LocalField.residueNormalizedAbsoluteValue_of_ord_one F hπ, inv_inv]
  have hχπ : (χ π⁻¹ : ℂ) = ((LocalField.residueCardinality F : ℂ)⁻¹) ^ k := by
    rw [hχu, hRπ, Complex.ofReal_natCast, zpow_neg, zpow_natCast, inv_pow]
  have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have hnorm : ‖(χ π⁻¹ : ℂ)‖ < 1 := by
    rw [hχπ, norm_pow, norm_inv, Complex.norm_natCast]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) hk.ne'
  refine (kpSimpleWhittakerCutoffIntegral_eq_shellSum hn P ψ i hg μF hμF H c hA hσ hn1 hχ1 hπ
    hnorm hψ0 hy hψy b K' hK' hK'1 v).trans ?_
  rw [hχπ]

end ShellSum

end Langlands.KazhdanPatterson
