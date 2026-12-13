import Langlands.Representation.RealReductive.ComplexTwistedInvariantExtensionStatement
import Langlands.Representation.RealReductive.ComplexTwistedWeylLocalSectionProof
import Langlands.Representation.RealReductive.TwistedConjugacyInKProof
import Langlands.Representation.RealReductive.TwistedOrbitProperProof
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.TwistedClassCount

/-! # Extending a compact class function along twisted conjugacy -/

noncomputable section

namespace Langlands.RealReductive

open Filter Set Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open TwistedWeyl UnitaryEulerPoincare
open scoped ContDiff Matrix.Norms.L2Operator _root_.Topology

set_option autoImplicit false

variable {n : ℕ}

local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "κ" => compactInvolution n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)

set_option maxHeartbeats 650000 in
variable (n) in
theorem complexTwistedInvariantExtension : ComplexTwistedInvariantExtensionStatement n := by
  classical
  intro C hC hCK hReg f hf hConj hZero
  let θ := (κ).inverseUnits
  let HasRep (g : G) := ∃ k : K, IsTwistedConjugate ⊤ θ k.val g
  let b (g : G) : ℂ := if h : HasRep g then f h.choose.val.val else 0
  let S := ⋃ k ∈ C, twistedClass (⊤ : Subgroup G) θ k
  have hσ (X : A) : (κ) X () = (1 : Matrix (Fin n) (Fin n) ℂ) * star (X ()) * 1 := by
    rw [compactInvolution_apply_eq_star, one_mul, mul_one]
    rfl
  have hValue (k : G) (hk : k ∈ K) {g : G} (h : IsTwistedConjugate ⊤ θ k g) :
      b g = f k.val := by
    have hRep : HasRep g := ⟨⟨k, hk⟩, h⟩
    change (if h : HasRep g then f h.choose.val.val else 0) = f k.val
    rw [dite_eq_left hRep]
    have he := isTwistedConjugate_top_trans h (isTwistedConjugate_top_symm hRep.choose_spec)
    obtain ⟨x, hx, hEq⟩ := twistedConjugacyInK n (κ) 1 (star_one _) hσ k hRep.choose.val
      hk hRep.choose.2 he
    rw [show θ x = x from compactInverseUnits_eq_self_of_mem_compact hx] at hEq
    rw [← hEq]
    exact hConj x hx k hk
  have hInv (g h : G) (hh : IsTwistedConjugate ⊤ θ g h) : b g = b h := by
    by_cases hRep : HasRep g
    · obtain ⟨k, hk⟩ := hRep
      rw [hValue k k.2 hk, hValue k k.2 (isTwistedConjugate_top_trans hk hh)]
    · have hRep' : ¬ HasRep h := by
        rintro ⟨k, hk⟩
        exact hRep ⟨k, isTwistedConjugate_top_trans hk (isTwistedConjugate_top_symm hh)⟩
      change (if h : HasRep g then f h.choose.val.val else 0) =
        (if h' : HasRep h then f h'.choose.val.val else 0)
      rw [dite_eq_right hRep, dite_eq_right hRep']
  have hSupport : Function.support b ⊆ S := by
    intro g hg
    by_cases hRep : HasRep g
    · obtain ⟨k, hk⟩ := hRep
      have hkC : (k : G) ∈ C := by
        by_contra hn
        exact hg ((hValue k k.2 hk).trans (hZero k k.2 hn))
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkC, hk⟩⟩
    · exact False.elim (hg (dite_eq_right hRep))
  have hClosed : IsClosed S := (twistedOrbitProper n (κ) 1 (star_one _) hσ C hC hCK
    (fun k hk => (compactTwistedNorm_eq_sq (hCK hk)).symm ▸ hReg k hk)).2
  refine ⟨b, fun k hk => hValue k hk ⟨1, Subgroup.one_mem _, by simp⟩,
    hInv, closure_minimal hSupport hClosed, ?_⟩
  intro g
  by_cases hg : g ∈ S
  · obtain ⟨k, hk, x, -, hx⟩ := mem_iUnion.mp hg |>.imp fun _ h => mem_iUnion.mp h
    let q₀ (h : G) := twistedConj θ x⁻¹ h
    let q (X : A) := x.val * X * (θ x⁻¹).val
    have hq₀g : q₀ g = k := by
      change twistedConj θ x⁻¹ g = k
      rw [← hx, ← twistedConj_apply, twistedConj_mul, mul_inv_cancel, twistedConj_one]
    have hq₀ : Continuous q₀ :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hPull : Tendsto q₀ (𝓝 g) (𝓝 k) := hq₀g ▸ hq₀.continuousAt
    obtain ⟨p, -, hp, hSection⟩ := complexTwistedWeylLocalSection n k (hCK hk) (hReg k hk)
      univ Filter.univ_mem
    refine ⟨fun X => f (p (q X) * k.val), ?_, ?_⟩
    · have hq : ContDiff ℝ ∞ q :=
        (contDiff_const.mul contDiff_id).mul contDiff_const
      have hqg : q g.val = k.val := congrArg Units.val hq₀g
      have hp' : ContDiffAt ℝ ∞ p (q g.val) := hqg.symm ▸ hp
      exact hf.contDiffAt.comp _ ((hp'.comp _ hq.contDiffAt).mul contDiffAt_const)
    · filter_upwards [hPull.eventually hSection] with h hh
      obtain ⟨t, -, ht, htw⟩ := hh
      have hk' : t.val * k ∈ K := (K).mul_mem (mem_squareTorus.mp t.2).1 (hCK hk)
      calc
        b h = b (q₀ h) := hInv _ _ ⟨x⁻¹, Subgroup.mem_top _, rfl⟩
        _ = f (t.val * k).val := hValue _ hk' htw
        _ = f (p (q h.val) * k.val) := by
          rw [Units.val_mul, ht]
          rfl
  · refine ⟨fun _ => 0, contDiffAt_const, ?_⟩
    filter_upwards [hClosed.isOpen_compl.mem_nhds hg] with h hh
    exact Function.notMem_support.mp fun hn => hh (hSupport hn)

end Langlands.RealReductive
