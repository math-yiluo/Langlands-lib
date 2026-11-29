import Langlands.Global.AdelicExponentOrbitSpan

/-! # Strict exponents from vanishing on a normalized split ray -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

private def vanishingPowerOrbit {X : Type*} (T : Module.End ℂ (X → ℂ)) : Submodule ℂ (X → ℂ) where
  carrier := {f | Tendsto (fun n : ℕ => (T ^ n) f) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto (fun n : ℕ => (T ^ n) 0) atTop (𝓝 (0 : X → ℂ))
    simp only [map_zero]
    exact tendsto_const_nhds
  add_mem' {f g} hf hg := by
    change Tendsto (fun n : ℕ => (T ^ n) (f + g)) atTop (𝓝 0)
    simp only [map_add]
    simpa only [zero_add] using hf.add hg
  smul_mem' a f hf := by
    change Tendsto (fun n : ℕ => (T ^ n) (a • f)) atTop (𝓝 0)
    simp only [map_smul]
    simpa only [smul_zero] using hf.const_smul a

private theorem mem_vanishingPowerOrbit_of_commute {X : Type*} {T S : Module.End ℂ (X → ℂ)}
    (hST : Commute T S) (hS : Continuous S) {f : X → ℂ} (hf : f ∈ vanishingPowerOrbit T) :
    S f ∈ vanishingPowerOrbit T := by
  have hEq (n : ℕ) : (T ^ n) (S f) = S ((T ^ n) f) :=
    LinearMap.congr_fun (hST.pow_left n).eq f
  change Tendsto (fun n : ℕ => (T ^ n) (S f)) atTop (𝓝 0)
  simp only [hEq]
  have h := (hS.tendsto (0 : X → ℂ)).comp hf
  simpa only [Function.comp_def, map_zero] using h

private theorem eq_zero_of_vanishingPowerOrbit_of_eigen {X : Type*} {T : Module.End ℂ (X → ℂ)}
    {r : ℂ} (hr : 1 ≤ ‖r‖) {f : X → ℂ} (hf : f ∈ vanishingPowerOrbit T) (he : T f = r • f) :
    f = 0 := by
  have hpow (n : ℕ) : (T ^ n) f = r ^ n • f := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, he, smul_smul, pow_succ]
  funext x
  have hlim : Tendsto (fun n : ℕ => ‖(T ^ n) f x‖) atTop (𝓝 0) := by
    have h := (tendsto_pi_nhds.mp hf x).norm
    simpa only [Pi.zero_apply, norm_zero] using h
  have hle (n : ℕ) : ‖f x‖ ≤ ‖(T ^ n) f x‖ := by
    rw [hpow, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hr)
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim hle)

private theorem eq_zero_of_vanishingPowerOrbit_of_shift_pow {X : Type*}
    {T : Module.End ℂ (X → ℂ)} {r : ℂ} (hr : 1 ≤ ‖r‖)
    {f : X → ℂ} (hf : f ∈ vanishingPowerOrbit T) (k : ℕ)
    (hkill : ((T - r • 1) ^ k) f = 0) : f = 0 := by
  let D := T - r • 1
  change (D ^ k) f = 0 at hkill
  induction k generalizing f with
  | zero => simpa using hkill
  | succ k ih =>
      have hT : T f ∈ vanishingPowerOrbit T := by
        change Tendsto (fun n : ℕ => (T ^ n) (T f)) atTop (𝓝 0)
        simpa only [← Module.End.mul_apply, ← pow_succ, Function.comp_def] using
          (hf.comp (tendsto_add_atTop_nat 1))
      have hDf : D f ∈ vanishingPowerOrbit T := by
        change T f - r • f ∈ vanishingPowerOrbit T
        exact (vanishingPowerOrbit T).sub_mem hT ((vanishingPowerOrbit T).smul_mem r hf)
      have hkill' : (D ^ k) (D f) = 0 := by
        simpa only [pow_succ, Module.End.mul_apply] using hkill
      have hDzero := ih hDf hkill'
      change T f - r • f = 0 at hDzero
      exact eq_zero_of_vanishingPowerOrbit_of_eigen hr hf (sub_eq_zero.mp hDzero)

namespace StandardParabolicFamily

open GroupScheme AdelicGroupPoints Langlands.HarishChandraSchwartz

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "A" => AdelicGroupPoints F G
local notation "P" => fam.P J
local notation "Param" => ComplexCharacterParameter F P
local notation "translate" => fam.splitComponentRepresentation J

attribute [local instance] positiveSplitComponentCommGroup

/-- If the half-modulus-normalized values of a finite exponent sum tend pointwise to
zero along the powers of a split component point, every nonzero component has
normalized character norm strictly below one there. -/
def NormalizedRayStrictExponentsStatement (b : fam.positiveSplitComponent J) : Prop :=
  ∀ (s : Finset Param) (c : Param → A → ℂ),
    (∀ lam ∈ s, fam.HasExponent J lam (c lam)) →
    (∀ g : A, Tendsto (fun n : ℕ => (∑ lam ∈ s, c lam)
      ((map F P G (fam.p J) b.val) ^ n * g) / fam.halfModulus J b.val ^ n) atTop (𝓝 0)) →
    ∀ lam ∈ s, c lam ≠ 0 → ‖parameterPower F P lam b.val‖ < 1

/-- Each exponent component inherits pointwise vanishing of the normalized ray by
split-component projection. Generalized eigenvectors with such a vanishing orbit
have strictly subunitary eigenvalues. -/
theorem normalizedRayStrictExponents (b : fam.positiveSplitComponent J) :
    fam.NormalizedRayStrictExponentsStatement J b := by
  intro s c hc hlim lam hlam hne
  let h := fam.halfModulus J b.val
  let x := map F P G (fam.p J) b.val
  let T : Module.End ℂ (A → ℂ) := h⁻¹ • translate b
  have h0 : h ≠ 0 := Complex.exp_ne_zero _
  have hp (n : ℕ) (f : A → ℂ) (g : A) :
      (T ^ n) f g = f (x ^ n * g) / h ^ n := by
    rw [show T = h⁻¹ • translate b from rfl, smul_pow, ← map_pow]
    change (h⁻¹) ^ n * f (map F P G (fam.p J) (b ^ n).val * g) = _
    rw [SubgroupClass.coe_pow, map_pow, div_eq_mul_inv, inv_pow, mul_comm]
  have hsum : (∑ mu ∈ s, c mu) ∈ vanishingPowerOrbit T := by
    change Tendsto (fun n : ℕ => (T ^ n) (∑ mu ∈ s, c mu)) atTop (𝓝 0)
    apply tendsto_pi_nhds.mpr
    intro g
    simpa only [hp, Pi.zero_apply] using hlim g
  have hstab (b' : fam.positiveSplitComponent J) (f : A → ℂ) (hf : f ∈ vanishingPowerOrbit T) :
      translate b' f ∈ vanishingPowerOrbit T := by
    have hCom : Commute T (translate b') := (commute_jointFamily translate b b').smul_left _
    have hCont : Continuous (translate b' : (A → ℂ) → A → ℂ) :=
      continuous_pi fun g => continuous_apply (map F P G (fam.p J) b'.val * g)
    exact mem_vanishingPowerOrbit_of_commute hCom hCont hf
  have hOrbit := fam.exponentComponent_mem_splitComponentOrbitSpan J hc lam hlam
  obtain ⟨D, hD⟩ := (fam.mem_splitComponentOrbitSpan_iff_exists_shift J _ _).mp hOrbit
  have hclim : c lam ∈ vanishingPowerOrbit T := by
    rw [← hD]
    exact fam.shiftAlgHom_mem (vanishingPowerOrbit T) hstab D _ hsum
  by_contra! hge
  have hw := fam.mem_jointGenEigenspace_of_hasUnnormalizedExponent J
    ((fam.hasExponent_iff J lam _).mp (hc lam hlam))
  obtain ⟨k, hk⟩ := mem_jointGenEigenspace.mp hw b
  let z := parameterPower F P lam b.val
  have hcancel : h⁻¹ * (z * h) = z := by
    calc
      h⁻¹ * (z * h) = z * (h⁻¹ * h) := by ring
      _ = z := by rw [inv_mul_cancel₀ h0, mul_one]
  have hscale : T - z • 1 = h⁻¹ • (translate b - (z * h) • 1) := by
    rw [smul_sub, smul_smul, hcancel]
  have hk' : ((T - z • 1) ^ k) (c lam) = 0 := by
    rw [hscale, smul_pow, LinearMap.smul_apply]
    rw [parameterPower_add] at hk
    exact smul_eq_zero_of_right _ hk
  exact hne (eq_zero_of_vanishingPowerOrbit_of_shift_pow hge hclim k hk')

end StandardParabolicFamily
end Langlands.Global
