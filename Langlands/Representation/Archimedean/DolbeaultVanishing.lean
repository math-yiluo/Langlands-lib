import Langlands.Representation.Archimedean.DolbeaultCentreHomotopy
import Langlands.Representation.Archimedean.DolbeaultCasimirVanishing
import Langlands.Representation.Archimedean.DolbeaultVanishingStatement

/-!
# Vanishing of the Dolbeault cohomology and index off the infinitesimal character

This file proves `DolbeaultVanishingStatement`. See `DolbeaultVanishing.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Algebra.EnvelopingRightDerivative

attribute [local instance 100] LieRing.ofAssociativeRing

open HermitianGrading in
/-- **Vanishing off the infinitesimal character.** -/
theorem dolbeaultVanishing : DolbeaultVanishingStatement := by
  intro K _ L _ _ _ P G E _ _ σK σ hσ z u μ hz hzK hzu hμ V _ _ ρ π hcov hbij
  obtain ⟨R⟩ := exists_rightDerivativeData G.kPlus G.minus G.isCompl_kPlus_minus
    G.lie_minus_minus'
  -- `d̄` preserves the cochains and `d̄ d̄ = 0`: the first components of the Casimir homotopy,
  -- for the empty family.
  obtain ⟨hd, hdd, -, hnat, -⟩ := dolbeaultCasimirHomotopy G (ι := Fin 0) (a := Fin.elim0)
    (b := Fin.elim0) (by simp) (by simp) (by simp) ρ π hcov σK σ
  -- The naturality component is not used; instantiating it at `V` fixes its universe level.
  have := @hnat V _ _ π LinearMap.id (fun _ _ => rfl)
  clear this hnat
  set T : Module.End ℂ V := UniversalEnvelopingAlgebra.lift ℂ π z - μ • 1 with hTdef
  have hTapply : ∀ v, T v = UniversalEnvelopingAlgebra.lift ℂ π z v - μ • v := fun v => by
    rw [hTdef, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  have hTπ : ∀ X v, T (π X v) = π X (T v) := by
    intro X v
    have h := congrArg (UniversalEnvelopingAlgebra.lift ℂ π)
      (Subalgebra.mem_center_iff.mp hz (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [map_mul, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] at h
    have h' := LinearMap.congr_fun h v
    simp only [Module.End.mul_apply] at h'
    rw [hTapply, hTapply, map_sub, map_smul, h']
  have hTρ : ∀ k v, T (ρ k v) = ρ k (T v) := by
    intro k v
    rw [hTapply, hTapply, map_sub, map_smul, lift_envelopingAd ρ π hcov k z v, hzK k]
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective T hbij
  let S : Module.End ℂ V := e.symm.toLinearMap
  have hTS : ∀ v, T (S v) = v := fun v => e.apply_symm_apply v
  have hSπ : ∀ X v, S (π X v) = π X (S v) := by
    intro X v
    apply hbij.1
    rw [hTS, hTπ, hTS]
  have hSρ : ∀ k v, S (ρ k v) = ρ k (S v) := by
    intro k v
    apply hbij.1
    rw [hTS, hTρ, hTS]
  -- in degree `0` the cocycles vanish
  have hz0 : ∀ c ∈ G.dolbeaultCochains ρ π σK σ 0, G.dolbeaultDifferential π 0 c = 0 →
      c = 0 := by
    intro c hc hdc
    ext Y e'
    have h := G.homotopy_identity_zero σ R z u hzu.2.2 π c hc.1 Y e'
    rw [hdc, map_zero, hμ] at h
    simp only [zero_apply, LinearMap.zero_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_smul] at h
    have hT0 : T (c Y e') = 0 := by
      rw [hTapply]
      exact h.symm
    have := hbij.1 (hT0.trans (map_zero T).symm)
    simpa using this
  -- in degree `q + 1` the cocycles are coboundaries
  have hex : ∀ q, ∀ w ∈ G.dolbeaultCochains ρ π σK σ (q + 1),
      G.dolbeaultDifferential π (q + 1) w = 0 →
        ∃ c ∈ G.dolbeaultCochains ρ π σK σ q, G.dolbeaultDifferential π q c = w := by
    intro q w hw hdw
    have hw' := G.compAlternatingMap_mem_dolbeaultCochains ρ π σK σ S hSπ hSρ hw
    have hdw' : G.dolbeaultDifferential π (q + 1)
        ((LinearMap.llcomp ℂ E V V S).compAlternatingMap w) = 0 := by
      rw [G.dolbeaultDifferential_compAlternatingMap π S hSπ, hdw,
        LinearMap.compAlternatingMap_zero]
    refine ⟨G.homotopy σ R z u π q ((LinearMap.llcomp ℂ E V V S).compAlternatingMap w),
      G.homotopy_mem σ R z u σK hσ hz hzK hzu.1 hzu.2.1 ρ π hcov q hw', ?_⟩
    ext Y e'
    have h := G.homotopy_identity_succ σ R z u hz hzu.2.2 π q _ hw'.1 Y e'
    rw [hdw', map_zero] at h
    simp only [zero_apply, LinearMap.zero_apply, add_zero] at h
    rw [h, hμ]
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.llcomp_apply, LinearMap.smul_apply,
      Module.End.one_apply, map_smul]
    rw [← hTapply, hTS]
  let d : ∀ q, G.dolbeaultCochains ρ π σK σ q →ₗ[ℂ] G.dolbeaultCochains ρ π σK σ (q + 1) :=
    fun q => (G.dolbeaultDifferential π q).restrict (hd q)
  refine ⟨fun q => ?_, fun hfin => ?_⟩
  · rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
    intro w _
    obtain ⟨hwC, hwK⟩ := Submodule.mem_inf.mp w.2
    cases q with
    | zero =>
      show w ∈ (⊥ : Submodule ℂ _)
      rw [Submodule.mem_bot]
      exact Subtype.ext (hz0 w.1 hwC (LinearMap.mem_ker.mp hwK))
    | succ q =>
      obtain ⟨c, hc, hdc⟩ := hex q w.1 hwC (LinearMap.mem_ker.mp hwK)
      exact ⟨c, hc, hdc⟩
  · have hker : LinearMap.ker (d 0) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      exact Subtype.ext (hz0 c.1 c.2 (congrArg Subtype.val hc))
    have hexact : ∀ q, LinearMap.ker (d (q + 1)) = LinearMap.range (d q) := by
      intro q
      ext c
      constructor
      · intro hc
        obtain ⟨c', hc', h⟩ :=
          hex q c.1 c.2 (congrArg Subtype.val (LinearMap.mem_ker.mp hc))
        exact ⟨⟨c', hc'⟩, Subtype.ext h⟩
      · rintro ⟨c', rfl⟩
        exact LinearMap.mem_ker.mpr (Subtype.ext (hdd q c'.1))
    have htop : Subsingleton (G.dolbeaultCochains ρ π σK σ (Module.finrank ℂ G.minus + 1)) :=
      ⟨fun x y => Subtype.ext ((G.alternatingMap_eq_zero_of_finrank_lt x.1).trans
        (G.alternatingMap_eq_zero_of_finrank_lt y.1).symm)⟩
    rw [dolbeaultIndex]
    exact sum_neg_one_pow_mul_finrank_eq_zero
      (C := fun q => G.dolbeaultCochains ρ π σK σ q) hfin d hker hexact _ htop

end Langlands.Archimedean
