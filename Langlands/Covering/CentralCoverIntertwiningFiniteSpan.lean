import Langlands.Covering.CentralCoverIntertwiningCenterIdeal
import Langlands.Covering.CentralCoverIntertwiningContinuationReduction
import Langlands.Global.AdelicIntertwiningWeakContinuationReduction

/-! A finite span for regular covering intertwining operators. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

set_option maxHeartbeats 3200000 in
theorem coverIntertwiningFiniteSpan : CoverIntertwiningFiniteSpanStatement.{u,v} := by
  classical
  intro F _ _ G P M U Q M' V A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ π' w c
    hG hU hq hV hl' hmul hproj hw E _ _ _ π σ jU jV hπ hσ hjU hjV
    K hK hK' N d rho hsmooth hcalc φ hmax hrho hφ
  let Ki := K.comap (ofInfinite F G).toMonoidHom
  let Γ := parabolicCoverSubgroup σ iV l' jV
  let T := intertwiningOperator hK hK' π σ iU l iV jV c π' w φ
  rcases Nat.eq_zero_or_pos N with hZero | hN
  · subst hZero
    let : Subsingleton (AdelicGroupPoints F G) := subsingleton_adelicGroupPoints_of_rank_zero' rho hrho
    have hσ₀ (x : rationalSubgroup F G) : σ x = 1 :=
      (congrArg σ (Subsingleton.elim x 1)).trans σ.map_one
    have hj₀ (x : parabolicUnipotentImage F q iV) : jV x = 1 :=
      (congrArg jV (Subsingleton.elim x 1)).trans jV.map_one
    have hΓ : Γ ≤ ⊥ := by
      refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact Subgroup.mem_bot.mpr (hj₀ x)
      · rintro _ ⟨x, _, rfl⟩
        exact Subgroup.mem_bot.mpr (hσ₀ x)
    have hφQ : IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ Ki rho φ :=
      ⟨fun x hx y => by rw [Subgroup.mem_bot.mp (hΓ hx), one_mul], hφ.2⟩
    let ψ : Fin 1 → E → ℂ := fun _ => φ
    refine ⟨1, ψ, fun _ => hφQ, 0, fun lam _ => ?_⟩
    let measure := intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)
    have hT : T lam = (measure.real univ : ℂ) • φ := by
      funext y
      simp only [T, intertwiningOperator, intertwiningIntegral, intertwiningIntegrand, parameterTwist,
        IsIwasawaCompact.heightPower_eq_one_of_subsingleton, hσ₀, inv_one,
        MonoidHom.comp_apply, hj₀, one_mul, mul_one, integral_const, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul, measure]
    change T lam ∈ Submodule.span ℂ (range ψ)
    rw [hT]
    exact (Submodule.span ℂ (range ψ)).smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)
  obtain ⟨Rs, hS⟩ := coverIntertwiningSmoothSlices F G P M U Q M' V A p iU l a r hA hT q iV l'
    π' w c hG hU hq hV hmul hw E π σ jU jV hπ hσ hjU hjV K hK hK' rho hN hrho hsmooth hcalc φ hmax hφ
  obtain ⟨Rz, J, hJ, hZ⟩ := coverIntertwiningUniformCenterIdeal F G P M U Q M' V A p iU l a r hA hT
    q iV l' π' w c hG hU hq hV hl' hmul hproj hw E π σ jU jV hπ hσ hjU hjV K hK hK' rho hN hrho
    hsmooth hcalc φ hmax hφ
  obtain ⟨Rg, hGrow⟩ := coverIntertwiningInvarianceGrowth iU l r hA hT iV l' π' w c hK hK' σ jV hπ hσ
    hjU hjV rho hN hrho hG hU hq hV hmul hw φ hφ.1 hφ.2.2.2.2
  obtain ⟨⟨L, hL, hLc, hFix⟩, hProfiles⟩ := coverIntertwiningCompactProfiles iU l iV π' w c hK hK' σ jV hπ
    hmax φ hφ.2.1
  obtain ⟨W, hW, -, -, hφW⟩ := exists_finite_coverCompactProfiles (π := π) Ki ⟨φ, hφ.2.1.1⟩ hφ.2.2.1
  let R := max (max Rs Rz) Rg
  let family : Set C(E, ℂ) := {f | ∃ lam, r.IsRegularParameter hA hT R lam ∧ (f : E → ℂ) = T lam}
  have hMem (f : C(E, ℂ)) (hf : f ∈ family) : f ∈ coverFixedProfileFunctions rho hsmooth hcalc Γ L Ki J W := by
    obtain ⟨lam, hreg, he⟩ := hf
    have hregS : r.IsRegularParameter hA hT Rs lam :=
      fun α hα => ((le_max_left Rs Rz).trans (le_max_left (max Rs Rz) Rg)).trans_lt (hreg α hα)
    have hregZ : r.IsRegularParameter hA hT Rz lam :=
      fun α hα => ((le_max_right Rs Rz).trans (le_max_left (max Rs Rz) Rg)).trans_lt (hreg α hα)
    have hregG : r.IsRegularParameter hA hT Rg lam :=
      fun α hα => (le_max_right (max Rs Rz) Rg).trans_lt (hreg α hα)
    obtain ⟨hInt, hCont, hSlice⟩ := hS lam hregS
    obtain ⟨hLeft, hMod⟩ := hGrow lam hregG
    have hSmooth : IsSmoothFunction π (T lam) := ⟨hCont, hSlice, L, hL, hFix lam⟩
    change IsLeftInvariantUnder Γ f ∧ IsSmoothFunction π f ∧ IsRightInvariantUnder L f ∧
      IsCoverCenterAnnihilated hsmooth hcalc (π := π) J f ∧ HasCoverCompactProfiles Ki W f ∧
        HasModerateGrowth rho π f
    rw [he]
    exact ⟨hLeft, hSmooth, hFix lam, hZ lam hregZ, hProfiles W hW hφW lam hInt, hMod⟩
  have hAuto (f : C(E, ℂ)) (hf : f ∈ family) :
      IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ Ki rho f := by
    let : FiniteDimensional ℂ W := hW
    obtain ⟨hLeft, hSmooth, -, hKill, hProfile, hMod⟩ := hMem f hf
    exact ⟨hLeft, hSmooth, hProfile.isInfiniteSubgroupFinite, ⟨J, hJ, hKill⟩, hMod⟩
  let : FiniteDimensional ℂ (Submodule.span ℂ (coverFixedProfileFunctions rho hsmooth hcalc Γ L Ki J W)) :=
    coverParabolicFixedProfileFiniteness F G Q M' V q iV l' hG hq hV hl' hmul E π σ jV hπ hσ hjV
      K hmax hK' rho hN hrho hsmooth hcalc L hL hLc J hJ W hW
  have hFamily : FiniteDimensional ℂ (Submodule.span ℂ family) :=
    Submodule.finiteDimensional_of_le (Submodule.span_mono (fun _ hf => hMem _ hf))
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset family).mp
    ((Submodule.fg_iff_finiteDimensional _).mpr hFamily)
  let ψ (i : Fin s.card) : E → ℂ := (s.equivFin.symm i).val
  refine ⟨s.card, ψ, fun i => hAuto _ (hs (s.equivFin.symm i).property), R, fun lam hreg => ?_⟩
  have hregS : r.IsRegularParameter hA hT Rs lam :=
    fun α hα => ((le_max_left Rs Rz).trans (le_max_left (max Rs Rz) Rg)).trans_lt (hreg α hα)
  let f : C(E, ℂ) := ⟨T lam, (hS lam hregS).2.1⟩
  have hf : f ∈ Submodule.span ℂ family := Submodule.subset_span ⟨lam, hreg, rfl⟩
  rw [hspan] at hf
  let coe : C(E, ℂ) →ₗ[ℂ] (E → ℂ) := ContinuousMap.coeFnLinearMap ℂ
  have he : coe '' (s : Set C(E, ℂ)) = range ψ := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨s.equivFin ⟨g, hg⟩, by simp only [ψ, Equiv.symm_apply_apply]; rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(s.equivFin.symm i).val, (s.equivFin.symm i).property, rfl⟩
  rw [← he, ← Submodule.map_span]
  exact ⟨f, hf, rfl⟩

end Langlands.Covering.CentralCover
