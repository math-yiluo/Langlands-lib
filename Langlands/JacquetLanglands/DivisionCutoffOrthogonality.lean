import Langlands.JacquetLanglands.DivisionCutoffCoefficient
import Langlands.BaseChange.SupercuspidalCutoffTraces

/-! # Orthogonality of cutoff coefficients of division units -/

noncomputable section

namespace Langlands.JacquetLanglands.DivisionCutoff

open MeasureTheory HarmonicAnalysis Langlands.BaseChange.PeriodicWindow
open Langlands.BaseChange (HasCentralCharacterRep)

universe u uV uW

variable (F D : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [TopologicalSpace D] [IsModuleTopology F D] [IsTopologicalRing D]
  [MeasurableSpace Dˣ] [BorelSpace Dˣ] [T2Space Dˣ] [LocallyCompactSpace Dˣ]
  [TotallyDisconnectedSpace Dˣ] (μ : Measure Dˣ) [μ.IsHaarMeasure]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (τ : Representation ℂ Dˣ V) (ρ : Representation ℂ Dˣ W)
  (hτ : IsAdmissible τ) (hρ : IsAdmissible ρ)

private def cutoffActionMap (k : SmoothDual τ) (w : W) : V →ₗ[ℂ] W where
  toFun v := Hecke.integratedAction μ ρ hρ.1 (cutoff F D τ hτ.1 v k) w
  map_add' x y := by
    rw [show cutoff F D τ hτ.1 (x + y) k = cutoff F D τ hτ.1 x k + cutoff F D τ hτ.1 y k by
      ext t
      change cutoff F D τ hτ.1 (x + y) k t = cutoff F D τ hτ.1 x k t + cutoff F D τ hτ.1 y k t
      simp only [cutoff_apply]
      by_cases ht : t ∈ window (ord F D) (Module.finrank F D) 0
      · simp only [Set.indicator_of_mem ht, map_add]
      · simp only [Set.indicator_of_notMem ht, add_zero], map_add, LinearMap.add_apply]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [show cutoff F D τ hτ.1 (c • x) k = c • cutoff F D τ hτ.1 x k by
      ext t
      change (window (ord F D) (Module.finrank F D) 0).indicator
        (fun g => k.val (τ g⁻¹ (c • x))) t = c * cutoff F D τ hτ.1 x k t
      simp only [map_smul, smul_eq_mul, cutoff_apply, Set.indicator_const_mul],
      map_smul, LinearMap.smul_apply]

private theorem cutoffActionMap_intertwines {z : Subgroup.center Dˣ}
    (hz : ord F D z = Module.finrank F D) {χτ χρ : Subgroup.center Dˣ →* ℂˣ}
    (hτχ : HasCentralCharacterRep τ χτ) (hρχ : HasCentralCharacterRep ρ χρ)
    (hχ : χτ z = χρ z) (k : SmoothDual τ) (w : W) (h : Dˣ) (v : V) :
    cutoffActionMap F D μ τ ρ hτ hρ k w (τ h v) =
      ρ h (cutoffActionMap F D μ τ ρ hτ hρ k w v) := by
  change Hecke.integratedAction μ ρ hρ.1 (cutoff F D τ hτ.1 (τ h v) k) w =
    ρ h (Hecke.integratedAction μ ρ hρ.1 (cutoff F D τ hτ.1 v k) w)
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro L
  classical
  rw [map_sub, sub_eq_zero, Hecke.integratedAction_dual,
    show L (ρ h (Hecke.integratedAction μ ρ hρ.1 (cutoff F D τ hτ.1 v k) w)) =
      (L ∘ₗ ρ h) (Hecke.integratedAction μ ρ hρ.1 (cutoff F D τ hτ.1 v k) w) from rfl,
    Hecke.integratedAction_dual]
  let Φ (t : Dˣ) : ℂ := k.val (τ t⁻¹ (τ h v)) * L (ρ t w)
  have hΦ : ∀ t, Φ ((z : Dˣ) * t) = Φ t := by
    intro t
    change k.val (τ ((z : Dˣ) * t)⁻¹ (τ h v)) * L (ρ ((z : Dˣ) * t) w) = _
    rw [mul_inv_rev, show (z.val)⁻¹ = z⁻¹.val from rfl, map_mul, Module.End.mul_apply,
      hτχ z⁻¹, map_smul, map_smul, map_mul, Module.End.mul_apply, hρχ z, map_smul, ← hχ]
    simp only [smul_eq_mul, Φ]
    rw [show (χτ z⁻¹ : ℂ) * k.val (τ t⁻¹ (τ h v)) * ((χτ z : ℂ) * L (ρ t w)) =
      ((χτ z⁻¹ : ℂ) * (χτ z : ℂ)) * (k.val (τ t⁻¹ (τ h v)) * L (ρ t w)) by ring,
      ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mul]
  have hcont : IsLocallyConstant Φ :=
    (((Hecke.orbitMap_locallyConstant τ (hτ.1 (τ h v))).comp_continuous continuous_inv).comp k.val).mul
      ((Hecke.orbitMap_locallyConstant ρ (hρ.1 w)).comp L)
  have hint (j : ℤ) : Integrable ((levelSet (ord F D) j).indicator Φ) μ := by
    have heq : (levelSet (ord F D) j).indicator Φ =
        fun t => (fun (a : ℤ) (b : ℂ) => if a = j then b else 0) (ord F D t) (Φ t) := by
      funext t
      simp only [Set.indicator_apply, mem_levelSet]
    have hc := isCompact_ord_preimage F D {j} (Set.finite_singleton j)
    have hs : HasCompactSupport ((levelSet (ord F D) j).indicator Φ) :=
      HasCompactSupport.intro hc (fun t ht => Set.indicator_of_notMem ht Φ)
    apply Continuous.integrable_of_hasCompactSupport _ hs
    rw [heq]
    exact ((isLocallyConstant_ord F D).comp₂ hcont
      (fun (a : ℤ) (b : ℂ) => if a = j then b else 0)).continuous
  have key := integral_window_comp_mul_left μ (ord_mul F D) hz hΦ hint h
  have hl (t : Dˣ) : cutoff F D τ hτ.1 (τ h v) k t * L (ρ t w) =
      (window (ord F D) (Module.finrank F D) 0).indicator Φ t := by
    rw [cutoff_apply, Set.indicator_mul_left]
  have hr (t : Dˣ) : cutoff F D τ hτ.1 v k t * (L ∘ₗ ρ h) (ρ t w) =
      (window (ord F D) (Module.finrank F D) 0).indicator (fun s => Φ (h * s)) t := by
    rw [cutoff_apply]
    by_cases ht : t ∈ window (ord F D) (Module.finrank F D) 0
    · simp only [Set.indicator_of_mem ht, Φ, mul_inv_rev, map_mul, Module.End.mul_apply,
        Representation.inv_self_apply, LinearMap.coe_comp, Function.comp_apply]
    · simp only [Set.indicator_of_notMem ht, zero_mul]
  simp_rw [hl, hr]
  exact key.symm

/-- The cutoff coefficient has zero trace on an inequivalent irreducible
representation with the same scalar action of the central period. -/
theorem distribution_cutoff_eq_zero_of_uniformizer_eq
    (hirr : τ.IsIrreducible) (hρirr : ρ.IsIrreducible) {z : Subgroup.center Dˣ}
    (hz : ord F D z = Module.finrank F D)
    {χτ χρ : Subgroup.center Dˣ →* ℂˣ}
    (hτχ : HasCentralCharacterRep τ χτ) (hρχ : HasCentralCharacterRep ρ χρ)
    (hχ : χτ z = χρ z) (hne : IsEmpty (ρ.Equiv τ)) (v : V) (k : SmoothDual τ) :
    Character.distribution μ ρ hρ (cutoff F D τ hτ.1 v k) = 0 := by
  let := hirr
  let := hρirr
  let : IsEmpty (τ.Equiv ρ) := ⟨fun e => hne.false e.symm⟩
  have hzero : Character.finiteRankIntegratedAction μ ρ hρ (cutoff F D τ hτ.1 v k) = 0 := by
    apply Subtype.ext
    ext w
    let A : τ.IntertwiningMap ρ :=
      (cutoffActionMap F D μ τ ρ hτ hρ k w).intertwiningMap_of_isIntertwiningMap τ ρ
        (fun h v => cutoffActionMap_intertwines F D μ τ ρ hτ hρ hz hτχ hρχ hχ k w h v)
    have hA : A = 0 := Subsingleton.elim _ _
    exact congrArg (fun B : τ.IntertwiningMap ρ => B v) hA
  rw [Character.distribution_apply, hzero, map_zero]

end Langlands.JacquetLanglands.DivisionCutoff
