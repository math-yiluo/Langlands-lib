import Langlands.Shimura.Unitary.HarrisClozelPlaceIntegralFibre

/-! # Integral conjugacy of equal-multiplier similitudes -/

noncomputable section

open IsLocalRing
open Langlands.TraceFormula

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {k O A : Type*} [CommRing k] [CommRing O] [Ring A]
  [Algebra k A] [Algebra O A] {σ : AlgebraInvolution k A} {R : Subalgebra O A}

/-- The elements of an integral order that are central in the ambient algebra. -/
def integralCenter (R : Subalgebra O A) : Subalgebra O A :=
  R ⊓ Subalgebra.center O A

private theorem mem_integralCenterUnits_of_mem {a : Aˣ} (ha : a ∈ subalgebraUnits R)
    (hc : (a : A) ∈ Subalgebra.center O A) :
    a ∈ subalgebraUnits (integralCenter R) := by
  refine ⟨⟨ha.1, hc⟩, ⟨ha.2, Subalgebra.mem_center_iff.mpr fun b => ?_⟩⟩
  exact (Commute.units_inv_right (u := a) (Subalgebra.mem_center_iff.mp hc b)).eq

private theorem map_mem_integralCenter (hσR : ∀ a ∈ R, σ a ∈ R) {a : A}
    (ha : a ∈ integralCenter R) : σ a ∈ integralCenter R := by
  refine ⟨hσR a ha.1, Subalgebra.mem_center_iff.mpr fun b => ?_⟩
  have h := congrArg σ (Subalgebra.mem_center_iff.mp ha.2 (σ b))
  simpa only [σ.apply_mul, σ.apply_apply] using h.symm

variable [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
  [Finite (ResidueField O)] [Module.Finite O R]

/-- In a finite integral order over a complete noetherian local ring with finite residue field,
the ordinary coset condition for a similitude with commutative integral centralizer gives
integral unitary conjugacy to an ambient conjugate with the same multiplier. The central norm
calculation uses a central integral element with invertible difference from its adjoint. -/
theorem exists_unitary_subalgebraUnits_conj_eq_of_same_multiplier
    {g₁ g₂ : Aˣ} (hg₁R : g₁ ∈ subalgebraUnits R) (hg₂R : g₂ ∈ subalgebraUnits R)
    (hcentral : ((σ.units g₁ * g₁ : Aˣ) : A) ∈ Subalgebra.center O A)
    (hmult : σ.units g₂ * g₂ = σ.units g₁ * g₁)
    (hK : IsTwistedCosetCondition (MonoidHom.id Aˣ) g₁ (subalgebraUnits R : Set Aˣ))
    (hcomm : ∀ a ∈ R, ∀ b ∈ R, Commute (g₁ : A) a → Commute (g₁ : A) b → Commute a b)
    (hσR : ∀ a ∈ R, σ a ∈ R) (c : O ≃+* O)
    (hc : ∀ a : O, σ (algebraMap O A a) = algebraMap O A (c a))
    {τ d : A} (hτ : τ ∈ integralCenter R) (hd : d ∈ integralCenter R)
    (hτd : (τ - σ τ) * d = 1) (hdτ : d * (τ - σ τ) = 1)
    {x : Aˣ} (hx : x⁻¹ * g₁ * x = g₂) :
    ∃ k ∈ σ.unitary, k ∈ subalgebraUnits R ∧ k⁻¹ * g₁ * k = g₂ := by
  let T := integralCenter R
  let m := σ.units g₁ * g₁
  have hmR : m ∈ subalgebraUnits R := by
    refine mul_mem (mem_subalgebraUnits.mpr ⟨hσR _ hg₁R.1, ?_⟩) hg₁R
    rw [← σ.units_inv]
    exact hσR _ hg₁R.2
  have hmfix : σ.units m = m := by rw [σ.units_mul, σ.units_units]
  have : Module.Finite O T :=
    Module.Finite.of_injective (Subalgebra.inclusion inf_le_left).toLinearMap
      (Subalgebra.inclusion_injective inf_le_left)
  have hTcomm (a : A) (ha : a ∈ T) (b : A) (_ : b ∈ T)
      (_ : Commute ((1 : Aˣ) : A) a) (_ : Commute ((1 : Aˣ) : A) b) : Commute a b :=
    (Subalgebra.mem_center_iff.mp ha.2 b : Commute b a).symm
  have hτ' : τ ∈ subalgebraCentralizer T ((1 : Aˣ) : A) :=
    mem_subalgebraCentralizer.mpr ⟨hτ, by simp⟩
  obtain ⟨z, _, hzT, hz⟩ :=
    exists_norm_of_mem_subalgebraUnits (σ := σ) (R := T) (γ := 1) (one_mem _)
      hTcomm (fun _ => map_mem_integralCenter hσR) c hc hτ' hd hτd hdτ m
      (by simp [mem_twistedCentralizer]) (mem_integralCenterUnits_of_mem hmR hcentral) hmfix
  have hzR : z ∈ subalgebraUnits R := ⟨hzT.1.1, hzT.2.1⟩
  have hzcomm (a : A) : Commute (z : A) a :=
    (Subalgebra.mem_center_iff.mp hzT.1.2 a : Commute a (z : A)).symm
  have hunitary (g : Aˣ) (hg : σ.units g * g = m) : g * z⁻¹ ∈ σ.unitary := by
    apply σ.mem_unitary_of_units_eq_inv
    rw [← mul_eq_one_iff_eq_inv, σ.units_mul, σ.units_inv]
    calc
      _ = (σ.units z)⁻¹ * (σ.units g * g) * z⁻¹ := by group
      _ = 1 := by rw [hg, hz]; group
  have hconj (g u : Aˣ) : u⁻¹ * (g * z⁻¹) * u = (u⁻¹ * g * u) * z⁻¹ := by
    have hc' : Commute z u := Units.ext (hzcomm (u : A)).eq
    calc
      _ = (u⁻¹ * g) * (z⁻¹ * u) := by group
      _ = _ := by rw [hc'.inv_left.eq]; group
  have hcoset : IsTwistedCosetCondition (MonoidHom.id Aˣ) (g₁ * z⁻¹)
      (subalgebraUnits R : Set Aˣ) := by
    intro u hu
    rw [MonoidHom.id_apply, hconj] at hu
    have h : u⁻¹ * g₁ * u ∈ subalgebraUnits R := by
      simpa using mul_mem hu hzR
    obtain ⟨v, hv, w, hw, he⟩ := hK u h
    refine ⟨v, ?_, w, hw, he⟩
    rw [mem_twistedCentralizer, MonoidHom.id_apply] at hv ⊢
    rw [hconj, hv]
  have hcomm' (a : A) (ha : Commute ((g₁ * z⁻¹ : Aˣ) : A) a) :
      Commute (g₁ : A) a := by
    simpa only [Units.val_mul, mul_assoc, Units.inv_mul, mul_one] using
      ha.mul_left (hzcomm a)
  have hτg : τ ∈ subalgebraCentralizer R ((g₁ * z⁻¹ : Aˣ) : A) :=
    mem_subalgebraCentralizer.mpr ⟨hτ.1, Subalgebra.mem_center_iff.mp hτ.2 _⟩
  obtain ⟨u, hu, huR, he⟩ := exists_unitary_subalgebraUnits_conj_eq
    (hunitary g₁ rfl) (hunitary g₂ hmult) hcoset
    (fun a ha b hb ha' hb' => hcomm a ha b hb (hcomm' a ha') (hcomm' b hb'))
    hσR c hc hτg hd.1 hτd hdτ (mul_mem hg₂R (inv_mem hzR)) (by rw [hconj, hx])
  exact ⟨u, hu, huR, mul_right_cancel ((hconj g₁ u).symm.trans he)⟩

end Langlands.Shimura.AlgebraInvolution
