import Langlands.Shimura.Satake.ChartRegularRepresentativeStatement

/-! # Construction of regular chart torus representatives -/

noncomputable section

open NumberField IsDedekindDomain Matrix WithZero
open scoped NumberField TensorProduct Valued WithZero

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzUnramified.Satake

open Langlands.Global.AdelicFunctoriality

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "F" => p.adicCompletion ℚ
local notation "Places" => FinitePlacesAbove K p
local notation "Matrices" => MatrixProduct K p n
local notation "Λ" => localCocharacters E K p n

private def perturbationUnit (p : HeightOneSpectrum (𝓞 ℚ)) : (p.adicCompletion ℚ)ˣ :=
  Units.mk0 (algebraMap ℚ (p.adicCompletion ℚ) ((1 + residuePrime p : ℕ) : ℚ))
    ((map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (by omega)))

private theorem valued_perturbationUnit :
    Valued.v (perturbationUnit p : F) = 1 := by
  have h : Valued.v ((residuePrime p : ℕ) : F) < 1 := by
    rw [valued_residuePrime, ← exp_zero]
    exact exp_lt_exp.mpr (by decide)
  rw [perturbationUnit, Units.val_mk0, map_natCast, Nat.cast_add, Nat.cast_one]
  exact Valued.v.map_one_add_of_lt h

private def perturbationExponent (i : Fin n) : ℤ :=
  (n : ℤ) - 1 - 2 * (i : ℤ)

private theorem perturbationExponent_rev (i : Fin n) :
    perturbationExponent (Fin.rev i) = -perturbationExponent i := by
  rw [perturbationExponent, perturbationExponent, rev_val_cast]
  ring

private theorem perturbationZpow_injective :
    Function.Injective (fun z : ℤ => (perturbationUnit p : F) ^ z) := by
  intro a b h
  let r : ℚ := ((1 + residuePrime p : ℕ) : ℚ)
  have hr : 1 < r := by
    change (1 : ℚ) < ((1 + residuePrime p : ℕ) : ℚ)
    exact_mod_cast (show 1 < 1 + residuePrime p from
      Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero residuePrime_ne_zero))
  apply zpow_right_injective₀ (lt_trans zero_lt_one hr) hr.ne'
  apply (algebraMap ℚ F).injective
  simpa only [map_zpow₀, r, perturbationUnit, Units.val_mk0] using h

private def diagonalUnit (a : Places → Fin n → Fˣ) : Matricesˣ where
  val := fun w => diagonal fun i => FiniteExtension.completionMap p w.1 (a w i : F)
  inv := fun w => diagonal fun i => FiniteExtension.completionMap p w.1
    ((a w i)⁻¹ : Fˣ)
  val_inv := by
    funext w
    simp only [Pi.mul_apply, Pi.one_apply, diagonal_mul_diagonal, ← map_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, map_one, diagonal_one]
  inv_val := by
    funext w
    simp only [Pi.mul_apply, Pi.one_apply, diagonal_mul_diagonal, ← map_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, map_one, diagonal_one]

variable (c : UnramifiedChart σ p n)

private theorem conj_completionMap_at (w : Places) (i : Fin n) (x : F) :
    c.conj w (FiniteExtension.completionMap p (placeConj (E := E) p w).1 x) =
      FiniteExtension.completionMap p w.1 x := by
  let M := chartEquiv c.charts (algebraMap F (F ⊗[ℚ] A) x)
  have hM : transportedInvolution σ c.charts M = M := by
    simp only [M, transportedInvolution, RingEquiv.symm_apply_apply,
      AlgebraInvolution.apply_algebraMap]
  have h := c.involution_eq M w i i
  rw [hM] at h
  simpa only [M, chartEquiv_algebraMap, Matrix.algebraMap_eq_diagonal,
    diagonal_apply_eq, Algebra.algebraMap_self, RingHom.id_apply, Pi.algebraMap_apply] using h.symm

private theorem transportedInvolution_diagonalUnit (a : Places → Fin n → Fˣ) :
    transportedInvolution σ c.charts (diagonalUnit a) =
      (diagonalUnit (fun w i => a (placeConj (E := E) p w) (Fin.rev i)) : Matrices) := by
  funext w
  apply Matrix.ext
  intro i j
  rw [c.transportedInvolution_apply]
  change c.conj w ((diagonal _) (Fin.rev j) (Fin.rev i)) = (diagonal _) i j
  rw [diagonal_apply, diagonal_apply]
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte, conj_completionMap_at c w i]
  · have h' : Fin.rev j ≠ Fin.rev i := fun e => h (Fin.rev_injective e).symm
    simp only [h, h', ↓reduceIte, map_zero]

private theorem perturbation_similitude :
    (diagonalUnit (fun (_ : Places) (i : Fin n) => perturbationUnit p ^ perturbationExponent i) :
      Matrices) *
      transportedInvolution σ c.charts
        (diagonalUnit (fun (_ : Places) (i : Fin n) => perturbationUnit p ^ perturbationExponent i)) =
      chartEquiv c.charts (algebraMap F (F ⊗[ℚ] A) (1 : F)) := by
  rw [transportedInvolution_diagonalUnit, map_one, map_one]
  funext w
  change diagonal _ * diagonal _ = (1 : Matrix (Fin n) (Fin n) (w.1.adicCompletion K))
  simp only [diagonal_mul_diagonal, perturbationExponent_rev, ← map_mul, ← Units.val_mul,
    ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, map_one, diagonal_one]

private def compactPerturbation : c.torus :=
  ⟨mkPoint c.charts (diagonalUnit (fun (_ : Places) i =>
      perturbationUnit p ^ perturbationExponent i)) 1 (perturbation_similitude c),
    (c.mem_torus_iff _).mpr (by
      rw [pointUnit_mkPoint]
      exact fun _ => isDiag_diagonal _)⟩

private theorem pointUnit_compactPerturbation :
    pointUnit c.charts (compactPerturbation c).1 =
      diagonalUnit (fun (_ : Places) (i : Fin n) => perturbationUnit p ^ perturbationExponent i) := by
  simp only [compactPerturbation, pointUnit_mkPoint]

private theorem compactPerturbation_mem_level : (compactPerturbation c).1 ∈ c.level := by
  apply diag_unit_mem_units
  · exact (compactPerturbation c).2.1
  · exact (compactPerturbation c).2.2
  · intro w i
    rw [pointUnit_compactPerturbation c]
    change Valued.v ((diagonal _) i i : w.1.adicCompletion K) = 1
    rw [diagonal_apply_eq, FiniteExtension.valuation_completionMap,
      Units.val_zpow_eq_zpow_val, map_zpow₀, valued_perturbationUnit, one_zpow, one_pow]

private def representative (m : Λ) : c.torus := c.cocharPoint m * compactPerturbation c

private def representativeEntries (m : Λ) (w : Places) (i : Fin n) : Fˣ :=
  rationalPrimeUnit p ^ m.1.1 w i * perturbationUnit p ^ perturbationExponent i

private theorem representative_diagonal (m : Λ) :
    HasChartDiagonal c (representative c m) (representativeEntries m) := by
  unfold HasChartDiagonal representative
  rw [Subgroup.coe_mul, map_mul, c.pointUnit_cocharPoint, Units.val_mul]
  funext w
  rw [Pi.mul_apply, cocharMatrixUnit_val, pointUnit_compactPerturbation c]
  change diagonal _ * diagonal _ = diagonal _
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [representativeEntries, Units.val_mul, map_mul, completionMap_rationalPrimeUnit]

private theorem representativeEntries_valuation (m : Λ) (w : Places) (i : Fin n) :
    Valued.v (representativeEntries m w i : F) = exp (-m.1.1 w i) := by
  rw [representativeEntries, Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀, valued_perturbationUnit, one_zpow, mul_one]
  rw [rationalPrimeUnit, Units.val_mk0, valued_residuePrime, ← exp_zsmul, smul_neg,
    smul_eq_mul, mul_one]

private theorem representativeEntries_injective (m : Λ) (w : Places) :
    Function.Injective (representativeEntries m w) := by
  intro i j h
  have hv := congrArg (fun u : Fˣ => Valued.v (u : F)) h
  simp only [representativeEntries_valuation] at hv
  have hm : m.1.1 w i = m.1.1 w j := neg_injective (exp_injective hv)
  have hp : (perturbationUnit p : F) ^ perturbationExponent i =
      (perturbationUnit p : F) ^ perturbationExponent j := by
    have h' : perturbationUnit p ^ perturbationExponent i =
        perturbationUnit p ^ perturbationExponent j := by
      simpa only [representativeEntries, hm, mul_right_inj] using h
    simpa only [Units.val_zpow_eq_zpow_val] using congrArg (fun u : Fˣ => (u : F)) h'
  have he := perturbationZpow_injective hp
  apply Fin.ext
  unfold perturbationExponent at he
  omega

private theorem pointUnit_weyl_conj_diagonal {g : LocalPoints σ p}
    {a : ∀ w : Places, Fin n → w.1.adicCompletion K}
    (h : (pointUnit c.charts g : Matrices) = fun w => diagonal (a w))
    (s : localWeylGroup E K p n) :
    (pointUnit c.charts (weylPoint c s * g * (weylPoint c s)⁻¹) : Matrices) =
      fun w => diagonal fun i => a w ((s.1 w)⁻¹ i) := by
  rw [← (weylPoint c).map_inv, map_mul, map_mul, Units.val_mul, Units.val_mul, h,
    pointUnit_weylPoint, pointUnit_weylPoint]
  change permMatrixProduct K p n s.1 * (fun w => diagonal (a w)) *
    permMatrixProduct K p n s.1⁻¹ = _
  rw [permMatrixProduct_mul_diagonal, mul_assoc, ← permMatrixProduct_mul, mul_inv_cancel,
    permMatrixProduct_one, mul_one]

private theorem conjugate_mem_torus (s : localWeylGroup E K p n) (t : c.torus) :
    weylPoint c s * t.1 * (weylPoint c s)⁻¹ ∈ c.torus := by
  obtain h := (c.mem_torus_iff t.1).mp t.2
  have hd : (pointUnit c.charts t.1 : Matrices) =
      fun w => diagonal (diag ((pointUnit c.charts t.1 : Matrices) w)) :=
    funext fun w => (h w).diagonal_diag.symm
  rw [c.mem_torus_iff, pointUnit_weyl_conj_diagonal c hd]
  exact fun _ => isDiag_diagonal _

variable (hp : IsUnramifiedAt p K) (hn : 0 < n)

/-- Compact perturbations of the cocharacter values provide regular Weyl representatives. -/
theorem chartRegularRepresentative : ChartRegularRepresentativeStatement c hp hn := by
  intro m s
  let t := representative c m
  let u' : c.torus := ⟨weylPoint c s * (compactPerturbation c).1 * (weylPoint c s)⁻¹,
    conjugate_mem_torus c s (compactPerturbation c)⟩
  let t' : c.torus := ⟨weylPoint c s * t.1 * (weylPoint c s)⁻¹, conjugate_mem_torus c s t⟩
  have ht' : t'.1 = (c.cocharPoint (s • m)).1 * u'.1 := by
    change weylPoint c s * ((c.cocharPoint m).1 * (compactPerturbation c).1) *
        (weylPoint c s)⁻¹ =
      (c.cocharPoint (s • m)).1 *
        (weylPoint c s * (compactPerturbation c).1 * (weylPoint c s)⁻¹)
    rw [← weylPoint_conj_cocharPoint]
    group
  have hu' : u'.1 ∈ c.level := c.level.mul_mem
    (c.level.mul_mem (weylPoint_mem_level c s) (compactPerturbation_mem_level c))
    (c.level.inv_mem (weylPoint_mem_level c s))
  exact ⟨t, t', representativeEntries m,
    ((chartValuation c hp hn).map_mul_mem _ _ (compactPerturbation_mem_level c)).trans
      (chartValuation_cocharPoint c hp hn m),
    by rw [ht', (chartValuation c hp hn).map_mul_mem _ _ hu', chartValuation_cocharPoint],
    rfl, representative_diagonal c m,
    pointUnit_weyl_conj_diagonal c (representative_diagonal c m) s,
    representativeEntries_injective m, representativeEntries_valuation m⟩

end Langlands.Shimura.KottwitzUnramified.Satake
