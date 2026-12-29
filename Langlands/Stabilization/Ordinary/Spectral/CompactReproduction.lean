import Langlands.Stabilization.Ordinary.Spectral.NormOneDetectionProof
import Langlands.Stabilization.Ordinary.Spectral.ProjectionContinuity

/-! # Finite weights reproducing centrally projected coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Set Langlands.CompactRepresentativeWeights Langlands.TraceFormula.Ordinary
open scoped Classical CompactlySupported Pointwise

namespace Langlands.Stabilization.Ordinary.Spectral.CompactReproduction

open NormOneDetectionProof

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (dk : Measure K) [IsFiniteMeasure dk]

/-- Pairing with representative weights restricted to the continuous functions
in a given coefficient space. -/
def pairing (V : Submodule ℂ C(K, ℂ)) :
    ↥(finiteWeights (K := K)) →ₗ[ℂ] Module.Dual ℂ V := by
  have hi (a f : C(K, ℂ)) : Integrable (fun k => a k * f k) dk :=
    (a.continuous.mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact
    { toFun := fun a =>
        { toFun := fun f => ∫ k, a.val k * f.val k ∂dk
          map_add' := by
            intro f g
            simp only [Submodule.coe_add, ContinuousMap.add_apply, mul_add]
            exact integral_add (hi _ _) (hi _ _)
          map_smul' := by
            intro c f
            simp only [SetLike.val_smul, ContinuousMap.smul_apply, RingHom.id_apply,
              smul_eq_mul, mul_left_comm _ c, integral_const_mul] }
      map_add' := by
        intro a b
        refine LinearMap.ext fun f => ?_
        change (∫ k, (a.val k + b.val k) * f.val k ∂dk) = _ + _
        simp only [add_mul]
        exact integral_add (hi _ _) (hi _ _)
      map_smul' := by
        intro c a
        refine LinearMap.ext fun f => ?_
        change (∫ k, c * a.val k * f.val k ∂dk) = c * ∫ k, a.val k * f.val k ∂dk
        simp only [mul_assoc,integral_const_mul] }

variable [dk.IsOpenPosMeasure]
    (hd : Dense (finiteWeights (K := K) : Set C(K, ℂ)))

include hd in
theorem onto (V : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ V] :
    Function.Surjective (pairing dk V) := by
  have h : (pairing dk V).range.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    apply (Submodule.mem_bot ℂ).mpr
    refine Subtype.ext (ContinuousMap.ext fun k => ?_)
    change f.val k = 0
    by_contra hne
    obtain ⟨a,ha,hn⟩ := exists_mem_finiteWeights_integral_ne_zero dk hd f.val hne
    exact hn ((Submodule.mem_dualCoannihilator f).mp hf _ ⟨⟨a,ha⟩,rfl⟩)
  apply LinearMap.range_eq_top.mp
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := (pairing dk V).range),
    h, Submodule.dualAnnihilator_bot]

include hd in
theorem reproduce (W : Submodule ℂ (K → ℂ)) (hw : W.FG) :
    ∃ a ∈ finiteWeights (K := K), ∀ f : K → ℂ, Continuous f → f ∈ W →
      (∫ k, a k * f k ∂dk) = f 1 := by
  let T : C(K, ℂ) →ₗ[ℂ] (K → ℂ) := ContinuousMap.coeFnLinearMap ℂ
  let V := W.comap T
  let s : V →ₗ[ℂ] W := (T.comp V.subtype).codRestrict W (fun f => f.property)
  have : FiniteDimensional ℂ W := Module.Finite.iff_fg.mpr hw
  have : FiniteDimensional ℂ V := FiniteDimensional.of_injective s
    (fun _ _ h => Subtype.ext (ContinuousMap.ext fun k => congrFun (congrArg Subtype.val h) k))
  let e : Module.Dual ℂ V := (LinearMap.proj 1).comp (T.comp V.subtype)
  obtain ⟨a,ha⟩ := onto dk hd V e
  exact ⟨a.val,a.property,fun f hf h => DFunLike.congr_fun ha ⟨⟨f,hf⟩,h⟩⟩

section Projection

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [SecondCountableTopology H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology K] [T2Space K] {Z : Subgroup H} (hz : IsClosed (Z : Set H))
    (dz : Measure Z) [IsFiniteMeasureOnCompacts dz] (χ : Z →* Circle) (hc : Continuous χ)

omit [dk.IsOpenPosMeasure] [T2Space H] [SecondCountableTopology H] in
include hz hc in
theorem commute (f : C_c(H, ℂ)) (a : C(K, ℂ)) (t : K → H) (ht : Continuous t) :
    (∫ z : Z, (∫ k, a k * f (z.val * t k) ∂dk) * (χ z : ℂ) ∂dz) =
      ∫ k, a k * CentralLift.project dz χ f (t k) ∂dk := by
  have : LocallyCompactSpace Z := hz.locallyCompactSpace
  let g (z : Z) (k : K) := a k * f (z.val * t k) * (χ z : ℂ)
  have hg : Continuous (Function.uncurry g) :=
    ((a.continuous.comp continuous_snd).mul (f.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul (ht.comp continuous_snd)))).mul
        (continuous_subtype_val.comp (hc.comp continuous_fst))
  let S := (Subtype.val : Z → H) ⁻¹' (tsupport f * (Set.range t)⁻¹)
  have hs : IsCompact S :=
    hz.isClosedEmbedding_subtypeVal.isCompact_preimage
      (f.hasCompactSupport.mul (isCompact_range ht).inv)
  have hgs : HasCompactSupport (Function.uncurry g) := by
    apply HasCompactSupport.intro (hs.prod (isCompact_univ (X := K)))
    rintro ⟨z,k⟩ h
    have he : f (z.val * t k) = 0 := by
      by_contra hn
      exact h ⟨⟨_,subset_tsupport f hn,(t k)⁻¹,Set.inv_mem_inv.mpr (Set.mem_range_self k),
        mul_inv_cancel_right _ _⟩,mem_univ _⟩
    simp only [Function.uncurry, g, he, mul_zero, zero_mul]
  calc
    _ = ∫ z, ∫ k, g z k ∂dk ∂dz := by simp only [g, integral_mul_const]
    _ = ∫ k, ∫ z, g z k ∂dz ∂dk := integral_integral_swap_of_hasCompactSupport hg hgs
    _ = _ := by simp only [g, mul_assoc, integral_const_mul, CentralLift.project]

include hz hc hd in
theorem reproduce_projection (W : Submodule ℂ (K → ℂ)) (hw : W.FG) :
    ∃ a ∈ finiteWeights (K := K), ∀ (f : C_c(H, ℂ)) (t : K → H), Continuous t →
      (fun k => CentralLift.project dz χ f (t k)) ∈ W →
      (∫ z : Z, (∫ k, a k * f (z.val * t k) ∂dk) * (χ z : ℂ) ∂dz) =
        CentralLift.project dz χ f (t 1) := by
  obtain ⟨a,ha,he⟩ := reproduce dk hd W hw
  refine ⟨a,ha,fun f t ht hf => ?_⟩
  rw [commute dk hz dz χ hc f a t ht]
  exact he _ ((continuous_centralLift_project hz dz χ hc f).comp ht) hf

end Projection
end Langlands.Stabilization.Ordinary.Spectral.CompactReproduction
