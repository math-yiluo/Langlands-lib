import Langlands.BaseChange.NormDeterminantWindowMeasure
import Langlands.BaseChange.SupercuspidalCutoffTraces
import Langlands.BaseChange.SupercuspidalWindowCoefficientCuspForm

/-! # Orthogonality of norm-windowed coefficients on distinct representations -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis SupercuspidalCutoff

universe u v uV uW

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [Module.Finite K F]
  [IsModuleTopology K F] {n : ℕ}

/-- A norm-windowed inverse coefficient of `π` acts by zero on an inequivalent
irreducible representation `ρ` with the same central character on the powers of
the scalar whose norm order gives the window width. -/
theorem integratedAction_normWindowCoefficient_eq_zero (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (z : Fˣ) (hz : determinantNormOrder K (GeneralLinear.scalar z : GeneralLinear n F) = k)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : GeneralLinear.IsSupercuspidal π)
    (hi : π.IsIrreducible) (ρ : Representation ℂ (GeneralLinear n F) W) (hρ : IsSmooth ρ)
    (hiρ : ρ.IsIrreducible) (hne : IsEmpty (π.Equiv ρ))
    (χ : Subgroup.zpowers (GeneralLinear.scalar z : GeneralLinear n F) →* ℂˣ)
    (hπχ : ∀ a : Subgroup.zpowers (GeneralLinear.scalar z : GeneralLinear n F),
      ∀ v, π a.val v = (χ a : ℂ) • v)
    (hρχ : ∀ a : Subgroup.zpowers (GeneralLinear.scalar z : GeneralLinear n F),
      ∀ w, ρ a.val w = (χ a : ℂ) • w) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
      (v : V) (ℓ : SmoothDual π) (φ : SchwartzBruhat (GeneralLinear n F)),
      (∀ g, φ g = determinantWindow K k g * ℓ.val (π g⁻¹ v)) →
      Hecke.integratedAction μ ρ hρ φ = 0 := by
  classical
  intro μ _ v ℓ φ hφ
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let G := GeneralLinear n F
  let s : G := GeneralLinear.scalar z
  have hs : Subgroup.zpowers s ≤ Subgroup.center G :=
    Subgroup.zpowers_le.mpr (scalar_mem_center F n z)
  have hψ (x : V) : ∃ f : SchwartzBruhat G,
      ∀ g, f g = determinantWindow K k g * coeff π ℓ.val x g := by
    obtain ⟨f, hf, -⟩ := supercuspidalWindowCoefficientCuspForm K F n hn π hπ
      k (fun _ => 1) (IsLocallyConstant.const 1) x ℓ
    exact ⟨f, fun g => by simpa only [coeff, mul_one] using hf g⟩
  choose ψ hψ using hψ
  have hφψ : φ = ψ v := by
    ext g
    exact (hφ g).trans (hψ v g).symm
  have hadd (x y : V) : ψ (x + y) = ψ x + ψ y := by
    ext g
    change ψ (x + y) g = ψ x g + ψ y g
    simp only [hψ, coeff, map_add, mul_add]
  have hsmul (c : ℂ) (x : V) : ψ (c • x) = c • ψ x := by
    ext g
    change ψ (c • x) g = c • ψ x g
    simp only [hψ, coeff, map_smul, smul_eq_mul]
    ring
  ext w
  let T : V →ₗ[ℂ] W :=
    { toFun := fun x => Hecke.integratedAction μ ρ hρ (ψ x) w
      map_add' := fun x y => by rw [hadd, map_add, LinearMap.add_apply]
      map_smul' := fun c x => by rw [hsmul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hT (h : G) (x : V) : T (π h x) = ρ h (T x) := by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro L
    rw [map_sub, sub_eq_zero]
    change L (Hecke.integratedAction μ ρ hρ (ψ (π h x)) w) =
      (L ∘ₗ ρ h) (Hecke.integratedAction μ ρ hρ (ψ x) w)
    rw [Hecke.integratedAction_dual, Hecke.integratedAction_dual]
    let a (g : G) := coeff π ℓ.val x (h⁻¹ * g) * L (ρ g w)
    have ha (t : Subgroup.zpowers s) (g : G) : a (t.val * g) = a g := by
      have ht : (χ t⁻¹ : ℂ) * (χ t : ℂ) = 1 := by
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      simp only [a, coeff, mul_inv_rev, map_mul, Module.End.mul_apply,
        show t.val⁻¹ = (t⁻¹).val from rfl, hπχ, hρχ, map_smul, smul_eq_mul]
      calc
        _ = ((χ t⁻¹ : ℂ) * (χ t : ℂ)) *
            (ℓ.val (π g⁻¹ (π h⁻¹⁻¹ x)) * L (ρ g w)) := by ring
        _ = _ := by rw [ht, one_mul]
    let r : G →* Multiplicative ℤ := normDeterminantOrderHom (K := K)
    have hr : Continuous fun g => (r g).toAdd := isLocallyConstant_determinantNormOrder.continuous
    have hD (c : ℤ) : MeasurableSet (degreeWindow r k c) :=
      hr.measurable (MeasurableSet.of_discrete (s := Set.Ico c (c + k)))
    have hint := setIntegral_degreeWindow_comp_mul_left r hr.measurable hk hz μ a ha h
    have hl (g : G) : ψ (π h x) g * L (ρ g w) = determinantWindow K k g * a g := by
      rw [hψ, coeff_rho]
      exact mul_assoc _ _ _
    have hr' (g : G) : ψ x g * (L ∘ₗ ρ h) (ρ g w) = determinantWindow K k g * a (h * g) := by
      rw [hψ]
      simp only [a, LinearMap.comp_apply, map_mul, Module.End.mul_apply, mul_assoc]
      rw [inv_mul_cancel_left]
    show ∫ g, ψ (π h x) g * L (ρ g w) ∂μ = ∫ g, ψ x g * (L ∘ₗ ρ h) (ρ g w) ∂μ
    have hwin (g : G) : determinantWindow K k g =
        (degreeWindow r k 0).indicator (fun _ => 1) g :=
      congrFun (determinantWindow_eq_indicator_degreeWindow k) g
    have hset (F' : G → ℂ) : ∫ g, determinantWindow K k g * F' g ∂μ =
        ∫ g in degreeWindow r k 0, F' g ∂μ := by
      rw [← integral_indicator (hD 0)]
      congr 1
      funext g
      rw [hwin g]
      by_cases hg : g ∈ degreeWindow r k 0
      · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, one_mul]
      · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]
    exact ((integral_congr_ae (Filter.Eventually.of_forall hl)).trans (hset a)).trans
      (hint.symm.trans ((hset (fun g => a (h * g))).symm.trans
        (integral_congr_ae (Filter.Eventually.of_forall hr')).symm))
  let I := T.intertwiningMap_of_isIntertwiningMap π ρ hT
  let := hi
  let := hiρ
  have hz : I = 0 := Subsingleton.elim _ _
  have hv := congrArg (fun J : π.IntertwiningMap ρ => J.toLinearMap v) hz
  change Hecke.integratedAction μ ρ hρ (ψ v) w = 0 at hv
  simpa only [hφψ, LinearMap.zero_apply] using hv

end Langlands.BaseChange
