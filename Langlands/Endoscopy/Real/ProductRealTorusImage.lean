import Langlands.Endoscopy.Real.ProductRealTorusShift
import Langlands.Endoscopy.Real.ProductRealTorusStandard

/-! # The standard image of composition with the elliptic torus lift -/

noncomputable section
set_option autoImplicit false
open scoped Matrix Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Weil.Archimedean EvenOrthogonal

variable {m n : ℕ} {ρ σ : RealWeil →* full m (1 : ℂˣ)}
  {β : LRep .archimedean RealWeil n}

theorem IsOrthogonalImage.transport (h : IsOrthogonalImage ρ β) (g : full m (1 : ℂˣ))
    (hg : ∀ w, g * σ w = ρ w * g) : IsOrthogonalImage σ β := by
  obtain ⟨e,he⟩ := h
  refine ⟨g.val.trans e,fun w x => ?_⟩
  have he' : g.val ((σ w).val x) = (ρ w).val (g.val x) :=
    congrArg (fun a : full m (1 : ℂˣ) => a.val x) (hg w)
  rw [LinearEquiv.trans_apply, he', he]
  rfl

namespace Cartan.TorusCocycle

variable {s : Shape} {χ : RealWeil →* ℤˣ} {f : EllipticLift m χ}
  (c : TorusCocycle s) (hn : s.NO = 2 * (m + 1)) (hf : IsEllipticLift f)

/-- The orthogonal section obtained by applying the elliptic L-embedding to the cocycle. -/
def composed (c : TorusCocycle s) (hn : s.NO = 2 * (m + 1)) (hf : IsEllipticLift f) :
    OrthogonalSection m χ :=
  ⟨f.comp (c.elliptic (chamberOrder hn)), MonoidHom.ext fun w =>
    hf.1 (c.elliptic (chamberOrder hn) w)⟩

theorem composed_ofWeights {k : Fin m → ℕ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    (ofWeights (stableExponent (chamberOrder hn) k)).composed hn hf = hf.sectionOf k := by
  apply Subtype.ext
  change f.comp ((ofWeights _).elliptic _) = f.comp _
  rw [elliptic_shifted hn ha hp]

private theorem res_eq (θ : Torus s →ₜ* ℂˣ) (z : ComplexWeil) (i : Half m) :
    ((ofCharacter θ).corrected (chamberOrder hn i)).res z =
      θ (axis (chamberOrder hn i) (CircleCocycle.ratio z)) * planeCharacter (torusRho m i) z := by
  rw [corrected_res, character_ofCharacter, chamberOrder_rho, zpow_natCast, map_pow,
    show Circle.toUnits (CircleCocycle.ratio z) = z / star z from Units.ext rfl]
  rfl

private theorem normalized_action (θ : Torus s →ₜ* ℂˣ) (w : RealWeil) (i : Half m) (v : ℂ × ℂ) :
    pairScale (((ofCharacter θ).elliptic (chamberOrder hn) w).left i)
        (twoDimensionalAction (planeCharacter (torusRho m i)) w v) =
      twoDimensionalAction ((ofCharacter θ).corrected (chamberOrder hn i)).res w v := by
  rw [elliptic_ofCharacter, twoDimensionalAction_apply, twoDimensionalAction_apply,
    CircleCocycle.res_neg_one, CircleCocycle.res_star, res_eq, planeCharacter_neg_one,
    planeCharacter_star]
  cases w.parity <;> simp [pairScale, mul_assoc, mul_comm]

theorem composed_ofCharacter_image (θ : Torus s →ₜ* ℂˣ) :
    IsOrthogonalImage ((ofCharacter θ).composed hn hf).toFull (ofCharacter θ).lift := by
  let E := chamberOrder hn
  let b := evenBasis hn E
  refine ⟨(torusPairs m).trans b.symm,fun w x => ?_⟩
  apply b.injective
  funext i
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change torusPairs m ((standard m χ (f ((ofCharacter θ).elliptic E w))).val x) i =
    planeProjection (E i) (((ofCharacter θ).lift.val w).val *ᵥ b.symm (torusPairs m x))
  rw [hf.2, planeProjection_action]
  change pairScale _ (twoDimensionalAction _ w _) =
    twoDimensionalAction _ w (b (b.symm (torusPairs m x)) i)
  rw [LinearEquiv.apply_symm_apply]
  exact normalized_action hn θ w i _

/-- The standard representation of the composed section is the corrected lift,
including when the cocycle has a nontrivial value at the lift of conjugation. -/
theorem composed_image : IsOrthogonalImage (c.composed hn hf).toFull c.lift := by
  let d := ofCharacter c.character
  have hd : d.Cohomologous c := (cohomologous_iff _ _).mpr (character_ofCharacter c.character)
  obtain ⟨t,ht⟩ := (cohomologous_iff_elliptic d c (chamberOrder hn)).mp hd
  let F := (standard m χ).comp f
  apply ((composed_ofCharacter_image hn hf c.character).congr (d.lift_class_congr hd)).transport
    (F (SemidirectProduct.inl t))
  intro w
  change F _ * F (c.elliptic (chamberOrder hn) w) = F (d.elliptic (chamberOrder hn) w) * F _
  rw [← map_mul, ← map_mul, ht]

end Cartan.TorusCocycle

end Langlands.Endoscopy.Real.ProductGlobalization
