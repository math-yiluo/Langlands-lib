import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleShellValues

/-! # Shell integrals of a simple intertwiner when the inducing subgroup contains the units -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped NNReal ValuativeRel commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

/-- A group identity: `b (x' γ x⁻¹) = [b, x'] [b γ, x⁻¹] (x' x⁻¹) (b γ)` when the commutator
`[b γ, x⁻¹]` commutes with `x'`. -/
theorem mul_conj_eq_commutator_mul {G : Type*} [Group G] (b x x' γ : G)
    (h : x' * ⁅b * γ, x⁻¹⁆ = ⁅b * γ, x⁻¹⁆ * x') :
    b * (x' * γ * x⁻¹) = ⁅b, x'⁆ * ⁅b * γ, x⁻¹⁆ * (x' * x⁻¹) * (b * γ) := by
  simp only [commutatorElement_def] at h ⊢
  calc b * (x' * γ * x⁻¹)
      = (b * x' * b⁻¹ * x'⁻¹) * (x' * (b * γ * x⁻¹ * (b * γ)⁻¹ * x⁻¹⁻¹)) * x⁻¹ * (b * γ) := by
        group
    _ = (b * x' * b⁻¹ * x'⁻¹) * ((b * γ * x⁻¹ * (b * γ)⁻¹ * x⁻¹⁻¹) * x') * x⁻¹ * (b * γ) := by
        rw [h]
    _ = (b * x' * b⁻¹ * x'⁻¹) * (b * γ * x⁻¹ * (b * γ)⁻¹ * x⁻¹⁻¹) * (x' * x⁻¹) * (b * γ) := by
        group

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section HilbertResidue

variable {n : ℕ}

/-- If `|n| = 1`, a homomorphism `Fˣ → μ_n(F)` is trivial on the principal units: they are
`n`-th powers (`exists_pow_eq_one_add`). -/
theorem eq_one_of_le_ord_sub_one (hn : (n : F) ≠ 0)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (φ : Fˣ →* rootsOfUnity n F) {u : Fˣ}
    (hu : ((1 : ℤ) : WithTop ℤ) ≤ FML.ord F ((u : F) - 1)) : φ u = 1 := by
  have hpos : 0 < FML.ord F ((u : F) - 1) := lt_of_lt_of_le (by exact_mod_cast zero_lt_one) hu
  obtain ⟨y, hy⟩ := exists_pow_eq_one_add hn1 hpos
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hyu : y ^ n = (u : F) := by rw [hy, add_sub_cancel]
  have hy0 : y ≠ 0 := fun h0 => by
    rw [h0, zero_pow hn0] at hyu
    exact u.ne_zero hyu.symm
  have hU : (Units.mk0 y hy0) ^ n = u :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hyu])
  rw [← hU, map_pow]
  exact hA _

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The multiplicative character `ā ↦ ε(H(a, ã))` of the residue field, for `a ∈ Fˣ`. It is
the residual character (`residueMulChar`) of `u ↦ ε(H(a, u))`, which is trivial on the principal
units when `|n| = 1`. -/
def hilbertResidueMulChar (hn : (n : F) ≠ 0)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (a : Fˣ) :
    MulChar 𝓀[F] ℂ :=
  residueMulChar (ε.val.comp (H a)) fun u hu => by
    rw [MonoidHom.comp_apply, eq_one_of_le_ord_sub_one hn hn1 hA (H a) hu, map_one]

theorem hilbertResidueMulChar_apply (hn : (n : F) ≠ 0)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (a : Fˣ)
    (b : 𝓀[F]ˣ) :
    hilbertResidueMulChar ε hn hn1 H hA a (b : 𝓀[F]) =
      ((ε.val (H a (residueLiftUnit b)) : ℂˣ) : ℂ) :=
  residueMulChar_apply _ _ b

end HilbertResidue

variable {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- Torus evaluations transform on the left under the inducing subgroup by its character:
`v(h m) = ω(h) v(m)`. -/
theorem torusEvaluation_mul_left (h : P.subgroup) (m : T̃) :
    letI := D.topology
    ∀ v : P.torusRepresentation.obj.obj,
      P.torusEvaluation ((h : T̃) * m) v = (P.character h : ℂ) * P.torusEvaluation m v :=
  fun v => v.val.property h m

set_option maxHeartbeats 1000000 in
/-- **Unit law at a torus evaluation.** Let `x` have coordinate `u` at position `i` and `1`
elsewhere, and suppose that `x` and `x' = g⁻¹ x g` lie in the inducing subgroup with the same
character value. Then for every vector `v`,
`v(b γ_{ut}) = ε(H(b_i b_{i+1}⁻¹ t⁻¹, u)) v(b γ_t)`. -/
theorem torusEvaluation_mul_kpSimpleGaussTorus_mul_left (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (c : ℤ)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) {i : Fin r} {g : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i)) {x : T̃} {u : Fˣ}
    (hx : torusUnits σ x = Pi.mulSingle i.castSucc u) (hxP : x ∈ P.subgroup)
    (hx'P : torusPermutationConj σ hg x ∈ P.subgroup)
    (hχ : P.character ⟨_, hx'P⟩ = P.character ⟨x, hxP⟩) (b : T̃) (t : Fˣ) :
    letI := D.topology
    ∀ v : P.torusRepresentation.obj.obj,
      P.torusEvaluation (b * kpSimpleGaussTorus hn i hg (u * t)) v =
        ((ε.val (H (torusUnits σ b i.castSucc * (torusUnits σ b i.succ)⁻¹ * t⁻¹) u) : ℂˣ) : ℂ) *
          P.torusEvaluation (b * kpSimpleGaussTorus hn i hg t) v := by
  let : TopologicalSpace σ.Extension := D.topology
  intro v
  let x' := torusPermutationConj σ hg x
  let γ := kpSimpleGaussTorus hn i hg t
  let ι := leviCoefficientInclusion σ (BlockShape.singletons (r + 1))
  have hab := simpleSwap_castSucc_ne_succ i
  have hx' : torusUnits σ x' = Pi.mulSingle i.succ u :=
    torusUnits_torusPermutationConj_mulSingle hg hx
  have hxinv : torusUnits σ x⁻¹ = Pi.mulSingle i.castSucc u⁻¹ := by
    rw [map_inv, hx, Pi.mulSingle_inv]
  let X : Fˣ := diagonalDeterminant (torusUnits σ b) ^ (2 * c + 1) / torusUnits σ b i.succ
  let Y : Fˣ := diagonalDeterminant (torusUnits σ (b * γ)) ^ (2 * c + 1) /
    torusUnits σ (b * γ) i.castSucc
  have hζ₁ : ⁅b, x'⁆ = ι (H X u) := by
    rw [commutatorElement_leviPreimage σ H c hσ, hx', torusCommutatorPairing_mulSingle H hskew]
  have hζ₂ : ⁅b * γ, x⁻¹⁆ = ι (H Y u⁻¹) := by
    rw [commutatorElement_leviPreimage σ H c hσ, hxinv, torusCommutatorPairing_mulSingle H hskew]
  have hcen : ∀ a, ι a ∈ Subgroup.center T̃ := fun a =>
    leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons (r + 1)) σ a
  have hcomm : x' * ⁅b * γ, x⁻¹⁆ = ⁅b * γ, x⁻¹⁆ * x' := by
    rw [hζ₂]
    exact Subgroup.mem_center_iff.mp (hcen _) x'
  have hdec : b * kpSimpleGaussTorus hn i hg (u * t) =
      ι (H X u) * ι (H Y u⁻¹) * (x' * x⁻¹) * (b * γ) := by
    rw [kpSimpleGaussTorus_mul_left hn hg hx t, ← hζ₁, ← hζ₂]
    exact mul_conj_eq_commutator_mul b x x' γ hcomm
  have hmem : ι (H X u) * ι (H Y u⁻¹) * (x' * x⁻¹) ∈ P.subgroup :=
    P.subgroup.mul_mem
      (P.subgroup.mul_mem (P.maximal.center_le (hcen _)) (P.maximal.center_le (hcen _)))
      (P.subgroup.mul_mem hx'P (P.subgroup.inv_mem hxP))
  have hsplit : (⟨_, hmem⟩ : P.subgroup) =
      ⟨ι (H X u), P.maximal.center_le (hcen _)⟩ * ⟨ι (H Y u⁻¹), P.maximal.center_le (hcen _)⟩ *
        (⟨x', hx'P⟩ * (⟨x, hxP⟩ : P.subgroup)⁻¹) := rfl
  -- the arithmetic of the coefficient
  have hY :
      Y = diagonalDeterminant (torusUnits σ b) ^ (2 * c + 1) * t / torusUnits σ b i.castSucc := by
    have hγu := torusUnits_kpSimpleGaussTorus (σ := σ) hn hg t
    have hdet := diagonalDeterminant_torusUnits_kpSimpleGaussTorus (σ := σ) hn hg t
    have hodd : ((-1 : Fˣ) ^ (2 * c + 1)) = -1 := Odd.neg_one_zpow ⟨c, rfl⟩
    have hγi : torusUnits σ γ i.castSucc = -t⁻¹ := by
      rw [hγu]; simp
    change (diagonalDeterminant (torusUnits σ (b * γ))) ^ (2 * c + 1) /
      torusUnits σ (b * γ) i.castSucc = _
    rw [map_mul, map_mul, hdet, Pi.mul_apply, hγi, mul_zpow, hodd]
    apply Units.ext
    simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_neg, Units.val_one,
      Units.val_inv_eq_inv_val]
    have ht0 : (t : F) ≠ 0 := t.ne_zero
    have hb0 : ((torusUnits σ b i.castSucc : Fˣ) : F) ≠ 0 :=
      (torusUnits σ b i.castSucc).ne_zero
    field_simp
  have hXY : H X u * H Y u⁻¹ =
      H (torusUnits σ b i.castSucc * (torusUnits σ b i.succ)⁻¹ * t⁻¹) u := by
    have hq : X / Y = torusUnits σ b i.castSucc * (torusUnits σ b i.succ)⁻¹ * t⁻¹ := by
      rw [hY]
      apply Units.ext
      simp only [X, Units.val_div_eq_div_val, Units.val_mul, Units.val_inv_eq_inv_val]
      have ht0 : (t : F) ≠ 0 := t.ne_zero
      have hb0 : ((torusUnits σ b i.castSucc : Fˣ) : F) ≠ 0 :=
        (torusUnits σ b i.castSucc).ne_zero
      have hb1 : ((torusUnits σ b i.succ : Fˣ) : F) ≠ 0 := (torusUnits σ b i.succ).ne_zero
      have hd0 : ((diagonalDeterminant (torusUnits σ b) ^ (2 * c + 1) : Fˣ) : F) ≠ 0 :=
        (diagonalDeterminant (torusUnits σ b) ^ (2 * c + 1)).ne_zero
      field_simp
    rw [map_inv, ← div_eq_mul_inv, ← MonoidHom.div_apply, ← map_div, hq]
  have h1 : P.character ⟨ι (H X u), P.maximal.center_le (hcen _)⟩ = ε.val (H X u) :=
    P.coefficient _
  have h2 : P.character ⟨ι (H Y u⁻¹), P.maximal.center_le (hcen _)⟩ = ε.val (H Y u⁻¹) :=
    P.coefficient _
  have hval : P.character ⟨_, hmem⟩ =
      ε.val (H (torusUnits σ b i.castSucc * (torusUnits σ b i.succ)⁻¹ * t⁻¹) u) := by
    rw [hsplit, map_mul, map_mul, map_mul, map_inv P.character ⟨x, hxP⟩, hχ, mul_inv_cancel,
      mul_one, h1, h2, ← map_mul, hXY]
  rw [hdec]
  refine (P.torusEvaluation_mul_left ⟨_, hmem⟩ (b * γ) v).trans ?_
  rw [hval]

end KPPrincipalSeriesCharacter

/-- A unit of the valuation ring has absolute value `1`. -/
theorem residueAbsoluteNNReal_of_ord_eq_zero {u : F} (hu : FML.ord F u = 0) :
    BaseChange.residueAbsoluteNNReal F u = 1 := by
  apply Subtype.ext
  change LocalField.residueNormalizedAbsoluteValue F u = 1
  have h := LocalField.residueNormalizedAbsoluteValue_of_ord_eq F (x := u) (n := 0)
    (by rw [hu]; rfl)
  simpa using h

variable (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin r) {g : σ.Extension}
  (hg : projection σ g = permutation (r + 1) F (simpleSwap i))

section UnitLaw

set_option maxHeartbeats 1000000 in
/-- **Unit law of the shell function, inducing-subgroup form.** Under the hypotheses of
`KPPrincipalSeriesCharacter.torusEvaluation_mul_kpSimpleGaussTorus_mul_left`, with
`b' = g⁻¹ b g`, `Φ(u t) = |u|⁻¹ ε(H(b'_i b'_{i+1}⁻¹ t⁻¹, u)) Φ(t)` for every vector `v`. -/
theorem kpSimpleShellUnits_mul_of_mem_subgroup (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) {x : T̃} {u : Fˣ}
    (hx : torusUnits σ x = Pi.mulSingle i.castSucc u) (hxP : x ∈ P.subgroup)
    (hx'P : torusPermutationConj σ hg x ∈ P.subgroup)
    (hχ : P.character ⟨_, hx'P⟩ = P.character ⟨x, hxP⟩) (b : T̃)
    (v : P.torusRepresentation.obj.obj) (t : Fˣ) :
    kpSimpleShellUnits hn P i hg b v (u * t) =
      ((((LocalFieldData.ofInstances F).normalizedAbsUnits u⁻¹ : ℝ≥0) : ℝ) : ℂ) *
        ((ε.val (H (torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
          (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ * t⁻¹) u) : ℂˣ) : ℂ) *
        kpSimpleShellUnits hn P i hg b v t := by
  let : TopologicalSpace σ.Extension := D.topology
  let N := (LocalFieldData.ofInstances F).normalizedAbsUnits
  let b' := torusPermutationConj σ hg b
  let ev := P.torusEvaluation b'
  let ρ := P.torusRepresentation.obj.representation
  let κ : ℂ := ((ε.val (H (torusUnits σ b' i.castSucc * (torusUnits σ b' i.succ)⁻¹ * t⁻¹) u) :
    ℂˣ) : ℂ)
  have h1 : kpSimpleShellUnits hn P i hg b v (u * t) =
      (((N (u * t)⁻¹ : ℝ≥0) : ℝ) : ℂ) * ev (ρ (kpSimpleGaussTorus hn i hg (u * t)) v) :=
    kpSimpleShellUnits_eq hn P i hg b (u * t) v
  have h2 : kpSimpleShellUnits hn P i hg b v t =
      (((N t⁻¹ : ℝ≥0) : ℝ) : ℂ) * ev (ρ (kpSimpleGaussTorus hn i hg t) v) :=
    kpSimpleShellUnits_eq hn P i hg b t v
  have h3 : ev (ρ (kpSimpleGaussTorus hn i hg (u * t)) v) =
      κ * ev (ρ (kpSimpleGaussTorus hn i hg t) v) :=
    (P.torusEvaluation_representation b' _ v).trans
      ((P.torusEvaluation_mul_kpSimpleGaussTorus_mul_left hn H c hσ hskew hg hx hxP hx'P hχ b' t
        v).trans (congrArg (κ * ·) (P.torusEvaluation_representation b' _ v).symm))
  have h4 : (((N (u * t)⁻¹ : ℝ≥0) : ℝ) : ℂ) =
      (((N u⁻¹ : ℝ≥0) : ℝ) : ℂ) * (((N t⁻¹ : ℝ≥0) : ℝ) : ℂ) := by
    rw [mul_inv, map_mul, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul]
  rw [h1, h2, h3, h4]
  ring

set_option maxHeartbeats 1000000 in
/-- **Unit law of the shell function on `F`, inducing-subgroup form.** Under the hypotheses of
`kpSimpleShellUnits_mul_of_mem_subgroup`, for `t ∈ Fˣ`,
`Φ(t u) = |u|⁻¹ ε(H(b'_i b'_{i+1}⁻¹ t⁻¹, u)) Φ(t)`. -/
theorem kpSimpleShellFunction_mul_of_mem_subgroup (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) {x : T̃} {u : Fˣ}
    (hx : torusUnits σ x = Pi.mulSingle i.castSucc u) (hxP : x ∈ P.subgroup)
    (hx'P : torusPermutationConj σ hg x ∈ P.subgroup)
    (hχ : P.character ⟨_, hx'P⟩ = P.character ⟨x, hxP⟩) (b : T̃)
    (v : P.torusRepresentation.obj.obj) (t : Fˣ) :
    kpSimpleShellFunction hn P i hg b v ((t : F) * (u : F)) =
      ((BaseChange.residueAbsoluteNNReal F (u : F) : ℝ) : ℂ)⁻¹ *
        ((ε.val (H (torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
          (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ * t⁻¹) u) : ℂˣ) : ℂ) *
        kpSimpleShellFunction hn P i hg b v t := by
  have h1 : (t : F) * (u : F) = ((u * t : Fˣ) : F) := by
    rw [Units.val_mul, mul_comm]
  have hN : ((((LocalFieldData.ofInstances F).normalizedAbsUnits u⁻¹ : ℝ≥0) : ℝ) : ℂ) =
      ((BaseChange.residueAbsoluteNNReal F (u : F) : ℝ) : ℂ)⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val, normalizedAbsUnits_val, NNReal.coe_inv,
      Complex.ofReal_inv]
  rw [h1, kpSimpleShellFunction_units, kpSimpleShellFunction_units,
    kpSimpleShellUnits_mul_of_mem_subgroup hn P i hg H c hσ hskew hx hxP hx'P hχ b v t, hN]

end UnitLaw

section ResidueCharacter

variable (ε) in
/-- The residual character of the shell function at `t`: the character
`ā ↦ ε(H(b'_i b'_{i+1}⁻¹ t⁻¹, ã))` of the residue field (`hilbertResidueMulChar`), where
`b' = g⁻¹ b g`. -/
def kpSimpleResidueCharacter (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (b : T̃)
    (t : Fˣ) : MulChar 𝓀[F] ℂ :=
  hilbertResidueMulChar ε hn hn1 H hA (torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
    (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ * t⁻¹)

/-- The hypothesis that for every unit `u` of the valuation ring some `x` with coordinate `u` at
position `i` and `1` elsewhere lies, together with `g⁻¹ x g`, in the inducing subgroup, with equal
character values. -/
def KPSimpleUnitsCompatible : Prop :=
  ∀ u : Fˣ, FML.ord F (u : F) = 0 → ∃ x : T̃, torusUnits σ x = Pi.mulSingle i.castSucc u ∧
    ∃ (hxP : x ∈ P.subgroup) (hx'P : torusPermutationConj σ hg x ∈ P.subgroup),
      P.character ⟨_, hx'P⟩ = P.character ⟨x, hxP⟩

set_option maxHeartbeats 1000000 in
/-- **Residual equivariance of the shell function.** If `KPSimpleUnitsCompatible` holds, then
`Φ(t ã) = χ_t(a) Φ(t)` for the residual character `χ_t = kpSimpleResidueCharacter`. -/
theorem kpSimpleShellFunction_mul_residueLift
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hJ : KPSimpleUnitsCompatible P i hg) (b : T̃)
    (v : P.torusRepresentation.obj.obj) (t : Fˣ) (a : 𝓀[F]ˣ) :
    kpSimpleShellFunction hn P i hg b v ((t : F) * residueLift (a : 𝓀[F])) =
      kpSimpleResidueCharacter ε hn i hg hn1 H hA b t a *
        kpSimpleShellFunction hn P i hg b v t := by
  let A : Fˣ := torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
    (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ * t⁻¹
  have hξ : ∀ u : Fˣ, ((1 : ℤ) : WithTop ℤ) ≤ FML.ord F ((u : F) - 1) →
      (ε.val.comp (H A)) u = 1 := fun u hu => by
    rw [MonoidHom.comp_apply, eq_one_of_le_ord_sub_one hn hn1 hA (H A) hu, map_one]
  have hf : ∀ u : Fˣ, FML.ord F (u : F) = 0 →
      kpSimpleShellFunction hn P i hg b v ((t : F) * (u : F)) =
        (((ε.val.comp (H A)) u : ℂˣ) : ℂ) * kpSimpleShellFunction hn P i hg b v t := by
    intro u hu
    obtain ⟨x, hx, hxP, hx'P, hχ⟩ := hJ u hu
    rw [kpSimpleShellFunction_mul_of_mem_subgroup hn P i hg H c hσ hskew hx hxP hx'P hχ b v t,
      residueAbsoluteNNReal_of_ord_eq_zero hu, NNReal.coe_one, Complex.ofReal_one, inv_one,
      one_mul]
    rfl
  exact apply_mul_residueLift_eq_residueMulChar (ε.val.comp (H A)) hξ hf a

end ResidueCharacter

section ShellValues

variable (ψ : UnitaryAdditiveCharacter F)

set_option maxHeartbeats 1000000 in
/-- **The shell of order `1`, inducing-subgroup form.** If `KPSimpleUnitsCompatible` holds, the
shell integral of order `1` is `vol(𝔭²) g(χ_ϖ⁻¹, ψ_𝓀) Φ(ϖ)`, with
`χ_ϖ = kpSimpleResidueCharacter` at the uniformizer. -/
theorem kpSimpleShellIntegral_one_eq_gaussSum_of_unitsCompatible [Fintype 𝓀[F]]
    (μF : @Measure F (borel F))
    (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) (b : T̃) (v : P.torusRepresentation.obj.obj) :
    letI : MeasurableSpace F := borel F
    kpSimpleShellIntegral hn P ψ i hg μF b v 1 = μF.real (FML.lattice F 2 : Set F) •
      (gaussSum (kpSimpleResidueCharacter ε hn i hg hn1 H hA b
          (Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)))⁻¹
          (residueAddChar ψ.complex hψ0) *
        kpSimpleShellFunction hn P i hg b v (LocalField.uniformizer F)) :=
  kpSimpleShellIntegral_one_eq_gaussSum hn P i hg ψ μF hμF H c hA hσ hn1 hχ1 hψ0 b v _
    (kpSimpleShellFunction_mul_residueLift hn P i hg hn1 H c hA hσ hskew hJ b v
      (Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)))

set_option maxHeartbeats 1000000 in
/-- **The shells of order `k ≤ 0`, inducing-subgroup form.** If `KPSimpleUnitsCompatible` holds,
the shell integral of order `k ≤ 0` is `vol(𝔭^{k+1}) (∑ₐ χ_{ϖ^k}(a)) Φ(ϖ^k)`, with
`χ_{ϖ^k} = kpSimpleResidueCharacter` at `ϖ^k`. -/
theorem kpSimpleShellIntegral_of_nonpos_of_unitsCompatible [Fintype 𝓀[F]]
    (μF : @Measure F (borel F))
    (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) (b : T̃) (v : P.torusRepresentation.obj.obj)
    {k : ℤ} (hk : k ≤ 0) :
    letI : MeasurableSpace F := borel F
    kpSimpleShellIntegral hn P ψ i hg μF b v k = μF.real (FML.lattice F (k + 1) : Set F) •
      ((∑ a, kpSimpleResidueCharacter ε hn i hg hn1 H hA b
          (Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F) ^ k) a) *
        kpSimpleShellFunction hn P i hg b v (LocalField.uniformizer F ^ k)) := by
  let π : Fˣ := Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)
  have hπk : ((π ^ k : Fˣ) : F) = LocalField.uniformizer F ^ k := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have hχ := kpSimpleShellFunction_mul_residueLift hn P i hg hn1 H c hA hσ hskew hJ b v (π ^ k)
  rw [hπk] at hχ
  exact kpSimpleShellIntegral_of_nonpos hn P i hg ψ μF hμF H c hA hσ hn1 hχ1 hψ0 b v hk _ hχ

set_option maxHeartbeats 1000000 in
/-- A shell of order `k ≤ 0` vanishes when the residual character `χ_{ϖ^k}` of
`kpSimpleShellIntegral_of_nonpos_of_unitsCompatible` is nontrivial. -/
theorem kpSimpleShellIntegral_of_nonpos_eq_zero_of_unitsCompatible [Fintype 𝓀[F]]
    (μF : @Measure F (borel F))
    (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) (b : T̃) (v : P.torusRepresentation.obj.obj)
    {k : ℤ} (hk : k ≤ 0)
    (hne : kpSimpleResidueCharacter ε hn i hg hn1 H hA b
      (Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F) ^ k) ≠ 1) :
    kpSimpleShellIntegral hn P ψ i hg μF b v k = 0 := by
  rw [kpSimpleShellIntegral_of_nonpos_of_unitsCompatible hn P i hg ψ μF hμF H c hA hσ hskew hn1
    hχ1 hJ hψ0 b v hk, MulChar.sum_eq_zero_of_ne_one hne, zero_mul, smul_zero]

end ShellValues

end Langlands.KazhdanPatterson
