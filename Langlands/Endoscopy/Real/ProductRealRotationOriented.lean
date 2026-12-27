import Langlands.Endoscopy.Real.ProductRealRotationCoordinates
import Langlands.Endoscopy.Real.ProductRealOrientedSpectrum

/-! # The oriented section and its plane signs in matrix coordinates -/

noncomputable section
set_option autoImplicit false
open Matrix Langlands.QuadraticForm
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

open Weil.Archimedean TorusCocycle
open EvenOrthogonal (dual full Space standard)

variable {s : Shape} {m : ℕ} (hn : s.NO = 2 * (m + 1)) {χ : RealWeil →* ℤˣ}
  {φ : OrthogonalSection m χ} {f : EllipticLift m χ} (hf : IsEllipticLift f)

theorem fullMatrix_composed (e : Index s → ℤ) (w : RealWeil) :
    fullMatrix hn (((ofWeights e).composed hn hf).toFull w) =
      weilAction (ofWeights e).corrected w := by
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨v,rfl⟩ := (axes hn).surjective x
  rw [fullMatrix_apply]
  apply (axisPairs (Index s)).injective
  funext i
  change axisPairs _ _ i = axisPairs _ (weilMatrix _ w *ᵥ _) i
  rw [axisPairs_axes, weilMatrix_action, axisPairs_axes, pairCoordinates_action,
    twoDimensionalAction_apply, CircleCocycle.res_neg_one, CircleCocycle.res_star,
    corrected_ofWeights]
  cases w.parity <;> simp [pairScale]

/-- The sign on the weight planes as a connected dual element of the composed section. -/
def dualSigns (hf : IsEllipticLift f) : PairSigns m →* dual m :=
  hf.dualMap.comp (ellipticSigns m)

theorem dualMatrix_dualMap (t : EllipticDual m) :
    dualMatrix hn (hf.dualMap t) = axisDiagonal (t ∘ (chamberOrder hn).symm) := by
  have ht : standard m χ (f (SemidirectProduct.inl t)) = (hf.dualMap t).val := by
    rw [← hf.inl_dualMap]
    change (hf.dualMap t).val * EvenOrthogonal.component m (1 : ℂˣ) (χ 1) = _
    rw [map_one, map_one, mul_one]
  change fullMatrix hn (hf.dualMap t).val = _
  rw [← ht]
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨v,rfl⟩ := (axes hn).surjective x
  rw [fullMatrix_apply]
  apply (axisPairs (Index s)).injective
  funext i
  obtain ⟨j,rfl⟩ := (chamberOrder hn).surjective i
  rw [axisPairs_axes, pairCoordinates_apply, hf.2]
  change pairScale (t j) (twoDimensionalAction _ 1 (torusPairs m v j)) = _
  rw [map_one]
  change pairScale (t j) (torusPairs m v j) = _
  simp [axisPairs, axisDiagonal, mulVec_diagonal, axisValue, axes, pairCoordinates_apply, pairScale]

theorem dualMatrix_signs (u : PairSigns m) :
    dualMatrix hn (dualSigns hf u) = signElement (chamberSigns hn u) := by
  change dualMatrix hn (hf.dualMap (ellipticSigns m u)) = _
  rw [dualMatrix_dualMap, signElement_eq]
  congr 1
  funext i
  change Units.map (Int.castRingHom ℂ).toMonoidHom (u ((chamberOrder hn).symm i)) =
    if u ((chamberOrder hn).symm i) = 1 then 1 else -1
  rcases Int.units_eq_one_or (u ((chamberOrder hn).symm i)) with h|h <;>
    apply Units.ext <;> simp [h]

theorem signGroup_image (u : PairSigns m) :
    dualMatrix hn '' {g | dualSigns hf u * g = g * dualSigns hf u} =
      signGroup (chamberSigns hn u) := by
  have hi : Function.Injective (dualMatrix hn) :=
    fun _ _ h => Subtype.ext (fullMatrix_injective hn h)
  ext A
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨?_,?_⟩
    · rw [← range_dualMatrix hn]
      exact ⟨g,rfl⟩
    · rw [← dualMatrix_signs hn hf, ← map_mul, ← map_mul, hg]
  · rintro ⟨ha,h⟩
    rw [← range_dualMatrix hn] at ha
    obtain ⟨g,rfl⟩ := ha
    refine ⟨g,hi ?_,rfl⟩
    rw [map_mul, map_mul, dualMatrix_signs]
    exact h

variable {e : Index s → ℤ}

include hf in
theorem oriented_iff_matrix : OrientedSpectrum φ e ↔
    ∃ A ∈ properMatrices (axisForm (Index s)), ∀ w, A * fullMatrix hn (φ.toFull w) =
      weilAction (ofWeights e).corrected w * A := by
  rw [OrientedSpectrum.iff_factors hn hf, factors_iff_full hf, ← range_dualMatrix hn]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨_,⟨g,rfl⟩,fun w => ?_⟩
    change fullMatrix hn g.val * _ = _ * fullMatrix hn g.val
    rw [← map_mul, hg, map_mul, fullMatrix_composed]
  · rintro ⟨_,⟨g,rfl⟩,hg⟩
    refine ⟨g,fun w => fullMatrix_injective hn ?_⟩
    rw [map_mul, map_mul, fullMatrix_composed]
    exact hg w

theorem signs_centralize (e : Index s → ℤ) (u : PairSigns m) :
    dualSigns hf u ∈ ((ofWeights e).composed hn hf).dualCentralizer := by
  rw [((orthogonalSection m χ).2 _).1, specialParameterCentralizer,
    fullParameterCentralizer, Subgroup.mem_comap, Subgroup.mem_centralizer_iff,
    Set.forall_mem_range]
  intro w
  apply fullMatrix_injective hn
  rw [map_mul, map_mul, fullMatrix_composed]
  change _ * dualMatrix hn (dualSigns hf u) = dualMatrix hn (dualSigns hf u) * _
  rw [dualMatrix_signs, weilAction_commutes]

include hn in
theorem dualSigns_injective : Function.Injective (dualSigns hf) := by
  intro u v he
  have h := congrArg (dualMatrix hn) he
  rw [dualMatrix_signs, dualMatrix_signs] at h
  funext i
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  have h' := congrArg (fun A : PlaneMatrix (Index s) =>
    A (chamberOrder hn i,false) (chamberOrder hn i,false)) h
  simpa [signElement, chamberSigns] using h'

include hf in
/-- The same conjugator puts the section in normal form and transports all the
signs back into its dual centralizer. -/
theorem oriented_signs (he : OrientedSpectrum φ e) :
    ∃ g : dual m, (∀ w, dualMatrix hn g * fullMatrix hn (φ.toFull w) =
        weilAction (ofWeights e).corrected w * dualMatrix hn g) ∧
      ∀ u, g⁻¹ * dualSigns hf u * g ∈ φ.dualCentralizer := by
  obtain ⟨g,hg⟩ := (factors_iff_full hf).mp ((OrientedSpectrum.iff_factors hn hf).mp he)
  refine ⟨g, fun w => ?_, fun u => ?_⟩
  · change fullMatrix hn g.val * _ = _ * fullMatrix hn g.val
    rw [← map_mul, hg, map_mul, fullMatrix_composed]
  · have hu := signs_centralize hn hf e u
    rw [((orthogonalSection m χ).2 _).1, specialParameterCentralizer,
      fullParameterCentralizer, Subgroup.mem_comap, Subgroup.mem_centralizer_iff,
      Set.forall_mem_range] at hu ⊢
    intro w
    simp only [Subgroup.subtype_apply] at hu
    apply mul_left_cancel (a := g.val)
    change g.val * (φ.toFull w * (g.val⁻¹ * (dualSigns hf u).val * g.val)) =
      g.val * (g.val⁻¹ * (dualSigns hf u).val * g.val * φ.toFull w)
    rw [← mul_assoc, hg, mul_assoc, ← mul_assoc g.val, mul_inv_cancel_left,
      ← mul_assoc, hu, mul_assoc, ← hg]
    simp [mul_assoc]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
