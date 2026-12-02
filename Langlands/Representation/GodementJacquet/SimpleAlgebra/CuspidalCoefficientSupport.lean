import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction
import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaData
import Langlands.Representation.Smooth.Contragredient.LawsProof
import Mathlib.LinearAlgebra.Projection

/-! # Vanishing of cuspidal coefficients near the nonzero singular locus -/

noncomputable section

open Filter Set Topology

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open Langlands.BaseChange
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

private theorem exists_reflexiveInverse {B : Type*} [Ring B] [IsSemisimpleRing B] (x : B) :
    ∃ t : B, x * t * x = x ∧ t * x * t = t := by
  let r : B →ₗ[B] B :=
    { toFun := fun a => a * x
      map_add' := fun a b => add_mul a b x
      map_smul' := fun a b => mul_assoc a b x }
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.range r)
  let P := (LinearMap.range r).projection C hC
  obtain ⟨s, hs⟩ := Submodule.projection_apply_mem hC (1 : B)
  have hs' : P 1 = s * x := hs.symm
  have hx : x ∈ LinearMap.range r := ⟨1, one_mul x⟩
  have hxs : x * (s * x) = x := by
    rw [← hs']
    calc
      x * P 1 = P (x * 1) := (P.map_smul x (1 : B)).symm
      _ = x := by rw [mul_one]; exact Submodule.projection_apply_left hC ⟨x, hx⟩
  have hxs' : x * s * x = x := (mul_assoc x s x).trans hxs
  refine ⟨s * x * s, ?_, ?_⟩
  · calc
      x * (s * x * s) * x = (x * s * x) * s * x := by noncomm_ring
      _ = x := by rw [hxs', hxs']
  · calc
      s * x * s * x * (s * x * s) = s * ((x * s * x) * s * x) * s := by noncomm_ring
      _ = _ := by rw [hxs', hxs']

variable {F B V : Type*} [Field F] [TopologicalSpace F]
  [IsTopologicalDivisionRing F] [T1Space F] [Ring B] [Algebra F B] [FiniteDimensional F B]
  [TopologicalSpace B] [IsModuleTopology F B] [IsSimpleRing B] [AddCommGroup V] [Module ℂ V]

private theorem eventually_biSmoothCoefficient_eq_zero (ρ : Representation ℂ Bˣ V)
    (hc : IsAbsolutelyCuspidal F ρ) (ℓ : SmoothDual ρ) (v : smoothVectors ρ)
    {x₀ : B} (hx₀ : x₀ ≠ 0) (hxnu : ¬ IsUnit x₀) :
    ∀ᶠ x in 𝓝 x₀, ∀ g : Bˣ, (g : B) = x → biSmoothCoefficient ρ ℓ v g = 0 := by
  let : IsArtinianRing B := IsArtinianRing.of_finite F B
  let := IsModuleTopology.isTopologicalRing F B
  obtain ⟨t, hxt, htx⟩ := exists_reflexiveInverse x₀
  -- The idempotent cuts out a corner that is killed by left multiplication by x₀.
  let e := 1 - t * x₀
  have hte : IsIdempotentElem (t * x₀) := by
    change t * x₀ * (t * x₀) = t * x₀
    rw [← mul_assoc, htx]
  have he : IsIdempotentElem e := hte.one_sub
  have he₀ : e ≠ 0 := fun h => hxnu (IsUnit.of_mul_eq_one_right t (sub_eq_zero.mp h).symm)
  have he₁ : e ≠ 1 := by
    intro h
    have h' : t * x₀ = 0 := sub_eq_self.mp h
    apply hx₀
    rw [← hxt, mul_assoc, h', mul_zero]
  have hxe : x₀ * e = 0 := by
    simp only [e, mul_sub, mul_one, ← mul_assoc, hxt, sub_self]
  have het : e * t = 0 := by simp only [e, sub_mul, one_mul, htx, sub_self]
  obtain ⟨K, hKw⟩ := v.property
  obtain ⟨L, hLℓ⟩ := ℓ.property
  have hL (u : Bˣ) (hu : u ∈ L) (w : V) : ℓ.val (ρ u w) = ℓ.val w := by
    have h := congrArg (fun a : Module.Dual ℂ V => a w) (hLℓ ⟨u⁻¹, L.inv_mem hu⟩)
    change ℓ.val (ρ (u⁻¹)⁻¹ w) = ℓ.val w at h
    simpa only [inv_inv] using h
  have hr : Tendsto (fun x : B => e + t * x) (𝓝 x₀) (𝓝 ((1 : Bˣ) : B)) := by
    have h : e + t * x₀ = 1 := sub_add_cancel _ _
    change Tendsto _ _ (𝓝 (1 : B))
    rw [← h]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
  obtain ⟨r, hr₁, hrval⟩ := finiteAlgebra_exists_tendsto_unit (F := F) hr
  -- The correction by r will give t * y = 1 - e on the unit locus near x₀.
  let y (x : B) := x * ((r x)⁻¹ : Bˣ).val
  have hy : Tendsto y (𝓝 x₀) (𝓝 x₀) := by
    simpa only [y, id_eq, Function.comp_apply, inv_one, Units.val_one, mul_one] using
      tendsto_id.mul ((Units.continuous_coe_inv.tendsto 1).comp hr₁)
  let W : Submodule ℂ V :=
    { carrier := {w | ∀ᶠ x in 𝓝 x₀, ∀ g : Bˣ, (g : B) = x → ℓ.val (ρ (g * (r x)⁻¹) w) = 0}
      zero_mem' := Eventually.of_forall fun _ _ _ => by rw [map_zero, map_zero]
      add_mem' := by
        intro w w' hw hw'
        filter_upwards [hw, hw'] with x hx hx' g hg
        rw [map_add, map_add, hx g hg, hx' g hg, add_zero]
      smul_mem' := by
        intro c w hw
        filter_upwards [hw] with x hx g hg
        rw [map_smul, map_smul, hx g hg, smul_zero] }
  have hW : Jacquet.Localization.relations ρ (upperCornerUnits F he) 1 ≤ W := by
    apply Submodule.span_le.2
    rintro _ ⟨⟨⟨u, z, rfl⟩, w⟩, rfl⟩
    let z₀ : B := z.toAdd.val
    obtain ⟨a, ha⟩ := z.toAdd.property
    change e * a * (1 - e) = z₀ at ha
    have hzx : x₀ * z₀ = 0 := by rw [← ha, ← mul_assoc, ← mul_assoc, hxe, zero_mul, zero_mul]
    have hz : z₀ * (1 - e) = z₀ := by
      rw [← ha, mul_assoc (e * a), he.one_sub.eq]
    have hk : Tendsto (fun x => 1 + y x * z₀ * t) (𝓝 x₀) (𝓝 ((1 : Bˣ) : B)) := by
      simpa only [Units.val_one, hzx, zero_mul, add_zero] using
        tendsto_const_nhds.add ((hy.mul tendsto_const_nhds).mul tendsto_const_nhds)
          (a := (1 : B)) (b := x₀ * z₀ * t)
    obtain ⟨k, hk₁, hkval⟩ := finiteAlgebra_exists_tendsto_unit (F := F) hk
    change ∀ᶠ x in 𝓝 x₀, ∀ g : Bˣ, (g : B) = x → _
    filter_upwards [hrval, hkval, hk₁.eventually (L.isOpen.mem_nhds L.one_mem)]
      with x hrx hkx hkL g hg
    let g' := g * (r x)⁻¹
    have hgv : (g' : B) = y x := by change (g : B) * _ = _; rw [hg]
    have her : e * (r x : B) = e := by
      rw [hrx, mul_add, he.eq, ← mul_assoc, het, zero_mul, add_zero]
    have her' : e * ((r x)⁻¹ : Bˣ).val = e := by
      calc
        _ = (e * (r x : B)) * ((r x)⁻¹ : Bˣ).val := by rw [her]
        _ = _ := by simp [mul_assoc]
    have ht' : t * (g' : B) = 1 - e := calc
      _ = (t * x) * ((r x)⁻¹ : Bˣ).val := by change t * ((g : B) * _) = _; rw [hg, ← mul_assoc]
      _ = ((r x : B) - e) * ((r x)⁻¹ : Bˣ).val := by rw [hrx, add_sub_cancel_left]
      _ = _ := by rw [sub_mul, Units.mul_inv, her']
    -- Right translation by the unipotent becomes a left translation in the stabilizer of ℓ.
    have hconj : k x * g' = g' * upperCornerUnitsHom F he z := by
      apply Units.ext
      change (k x : B) * (g' : B) = (g' : B) * (1 + z₀)
      rw [hkx, ← hgv, add_mul, one_mul, mul_assoc ((g' : B) * z₀), ht', mul_assoc, hz,
        mul_add, mul_one]
    change ℓ.val (ρ g' (ρ (upperCornerUnitsHom F he z) w - (1 : ℂ) • w)) = 0
    rw [one_smul, map_sub, map_sub, ← Module.End.mul_apply, ← map_mul, ← hconj, map_mul,
      Module.End.mul_apply, hL (k x) hkL, sub_self]
  have hv : v.val ∈ W := hW (hc e he he₀ he₁ ▸ Submodule.mem_top)
  change ∀ᶠ x in 𝓝 x₀, ∀ g : Bˣ, (g : B) = x → _ at hv
  filter_upwards [hv, hr₁.eventually (K.isOpen.mem_nhds K.one_mem)] with x hvx hrK g hg
  have heq : ρ ((r x)⁻¹) v.val = v.val := hKw ⟨(r x)⁻¹, K.inv_mem hrK⟩
  change ℓ.val (ρ g v.val) = 0
  simpa only [map_mul, Module.End.mul_apply, heq] using hvx g hg

/-- The extension by zero of a bi-smooth cuspidal coefficient vanishes on a neighborhood of each
nonzero singular element of the algebra. -/
theorem eventually_simpleCoefficient_eq_zero (ρ : Representation ℂ Bˣ V)
    (hc : IsAbsolutelyCuspidal F ρ) {f : B → ℂ} (hf : f ∈ simpleCoefficients ρ)
    {x₀ : B} (hx₀ : x₀ ≠ 0) (hxnu : ¬ IsUnit x₀) : ∀ᶠ x in 𝓝 x₀, f x = 0 := by
  have h (c : Bˣ → ℂ) (hc' : c ∈ biSmoothMatrixCoefficients ρ) :
      ∀ᶠ x in 𝓝 x₀, ∀ g : Bˣ, (g : B) = x → c g = 0 := by
    induction hc' using Submodule.span_induction with
    | mem c hc' =>
      obtain ⟨ℓ, v, rfl⟩ := hc'
      exact eventually_biSmoothCoefficient_eq_zero ρ hc ℓ v hx₀ hxnu
    | zero => exact Eventually.of_forall fun _ _ _ => rfl
    | add c d _ _ hc' hd' =>
      filter_upwards [hc', hd'] with x hx hy g hg
      change c g + d g = 0
      rw [hx g hg, hy g hg, add_zero]
    | smul a c _ hc' =>
      filter_upwards [hc'] with x hx g hg
      change a * c g = 0
      rw [hx g hg, mul_zero]
  filter_upwards [h _ hf.1] with x hx
  by_cases hu : IsUnit x
  · simpa only [hu.unit_spec] using hx hu.unit hu.unit_spec
  · exact hf.2 x hu

end Langlands.GodementJacquet.SimpleAlgebra
