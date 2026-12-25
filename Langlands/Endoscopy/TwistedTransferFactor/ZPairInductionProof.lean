import Langlands.Endoscopy.TwistedTransferFactor.ZPairInduction
import Langlands.Endoscopy.TwistedTransferFactor.ZPairLiftProof

namespace Langlands.Endoscopy.TwistedTransferFactor

open Topology InducedCentre

private theorem continuous_translation {W Γ C : Type*} [Group W] [Group Γ] [CommGroup C]
    [TopologicalSpace W] [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace C]
    (σ : W →* Γ) (hσ : Continuous σ) :
    letI := translation σ C
    ContinuousSMul W (Γ → C) := by
  let := translation σ C
  have he : Continuous (fun x : Γ × (Γ → C) ↦ x.2 x.1) :=
    continuous_prod_of_discrete_left.mpr fun a ↦ continuous_apply a
  constructor
  apply continuous_pi
  intro a
  have ht : Continuous (fun g : Γ ↦ a * g) := continuous_of_discreteTopology
  exact he.comp (((ht.comp hσ).comp continuous_fst).prodMk continuous_snd)

private theorem project_eq {W Γ C : Type*} [Group W] [Group Γ] [CommGroup C]
    [MulDistribMulAction Γ C] (σ : W →* Γ) :
    letI := translation σ C
    letI := quotientAction σ C
    ∀ (t : W) f, project C Γ (t • f) = t • project C Γ f := by
  let := translation σ C
  let := quotientAction σ C
  intro t f
  apply Subtype.ext
  funext a
  change f (a * σ t) / (a • f (1 * σ t)) =
    f (a * σ t) / ((a * σ t) • f 1) / (a • (f (1 * σ t) / ((1 * σ t) • f 1)))
  rw [one_mul, smul_div', mul_smul, div_div_div_cancel_right]

private theorem in_kernel {Γ C : Type*} [Group Γ] [CommGroup C] [MulDistribMulAction Γ C]
    (f : Γ → C) : f ∈ (project C Γ).ker ↔ ∀ a, f a = a • f 1 := by
  constructor
  · intro h a
    have h' : project C Γ f = 1 := h
    exact div_eq_one.mp (congrArg (fun u : normalized C Γ ↦ u.val a) h')
  · intro h
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    funext a
    exact div_eq_one.mpr (h a)

/-- Coinduce the map over the splitting subgroup and project to normalized functions. -/
theorem zPairInduction : ZPairInductionStatement := by
  intro W E B _ _ _ _ _ _ _ _ p q hp hq i hi hqi c hc hpc P hP s hs hqs hsc
    Γ _ _ _ _ σ hσ hsurj C _ _ _ _ _ hH j hj hji hqj hjc hsj ρ hρ hρi
  let τ := σ.comp (p.comp P.subtype)
  have hτ : Continuous τ := hσ.comp hP.continuous
  have ht : Function.Surjective τ := hsurj.comp hP.surjective
  choose r hr using ht
  let k (a : Γ) (z : P) : τ.ker := ⟨r a * z / r (a * τ z),
    τ.div_mem_ker_iff.mpr (by rw [map_mul, hr, hr])⟩
  let u (z : P) (a : Γ) : C := ρ (k a z)
  have hu : Continuous u := by
    apply continuous_pi
    intro a
    have e : Continuous (fun g : Γ ↦ r (a * g)) := continuous_of_discreteTopology
    exact hρ.comp (((continuous_const.mul continuous_id).div' (e.comp hτ)).subtype_mk _)
  let := translation σ C
  let := quotientAction σ C
  let : ContinuousSMul W (Γ → C) := continuous_translation (C := C) σ hσ
  have uc (z y : P) : u (z * y) = p z • u y * u z := by
    funext a
    have eq : k a (z * y) = k a z * k (a * τ z) y := by
      apply Subtype.ext
      change r a * (z * y) / r (a * τ (z * y)) =
        r a * z / r (a * τ z) * (r (a * τ z) * y / r (a * τ z * τ y))
      rw [map_mul, mul_assoc a]
      simp only [div_eq_mul_inv]
      group
    change ρ (k a (z * y)) = ρ (k (a * τ z) y) * ρ (k a z)
    rw [eq, map_mul, mul_comm]
  let J := j.comp ((Pi.evalMonoidHom (fun _ : Γ ↦ C) 1).comp (project C Γ).ker.subtype)
  have hJ : Continuous J := hj.comp ((continuous_apply 1).comp continuous_subtype_val)
  have hJact (t : W) (v v' : (project C Γ).ker) (hv : t • v.val = v'.val) :
      s t * J v = J v' * s t := by
    change s t * j (v.val 1) = j (v'.val 1) * s t
    rw [hsj, ← hv]
    change j (σ t • v.val 1) * s t = j (v.val (1 * σ t)) * s t
    rw [one_mul, (in_kernel _).mp v.property (σ t)]
  have hπ : Continuous (project C Γ) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    exact (continuous_apply a).div' (continuous_const.smul (continuous_apply 1))
  have hsur : Function.Surjective (project C Γ) := by
    intro f
    refine ⟨f.val, Subtype.ext ?_⟩
    funext a
    change f.val a / (a • f.val 1) = f.val a
    rw [show f.val 1 = 1 from f.property, smul_one, div_one]
  refine zPairLift p q hp hq i hi hqi c hc hpc P hP s hs hqs hsc (project C Γ) hπ hsur
    (project_eq σ) hH J hJ (fun _ ↦ hqj _) (fun _ _ ↦ hjc _ _) hJact u hu uc ?_
  intro z hz
  have tz : τ z = 1 := by change σ (p z) = 1; rw [hz, map_one]
  let z₀ : τ.ker := ⟨z, tz⟩
  have e (a : Γ) : u z a = a • ρ z₀ := by
    have ke : (k a z).val = r a * z / r a := by dsimp [k]; rw [tz, mul_one]
    have hk : p (k a z).val.val = 1 := by
      rw [ke, Subgroup.coe_div, Subgroup.coe_mul, map_div, map_mul, hz, mul_one, div_self']
    have eq : (r a).val * z.val = (k a z).val.val * (r a).val := by
      rw [ke, Subgroup.coe_div, Subgroup.coe_mul, div_mul_cancel]
    have eq' := hsc (r a) ⟨z.val, hz⟩ ⟨(k a z).val.val, hk⟩ eq
    rw [← hρi z₀ hz, ← hρi (k a z) hk, hsj, show σ (p (r a)) = a from hr a] at eq'
    exact hji (mul_right_cancel eq'.symm)
  have h1 : u z 1 = ρ z₀ := (e 1).trans (one_smul _ _)
  have hk : u z ∈ (project C Γ).ker := (in_kernel _).mpr (by rw [h1]; exact e)
  refine ⟨⟨u z, hk⟩, rfl, ?_⟩
  change j (u z 1) = _
  rw [h1]
  exact hρi z₀ hz

end Langlands.Endoscopy.TwistedTransferFactor
