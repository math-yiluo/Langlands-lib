import Langlands.Endoscopy.Real.RealEllipticBlockWeilStatement
import Langlands.Endoscopy.Real.CompactBinaryCentralizerStatement

/-! # The two odd orthogonal blocks over the real Weil group -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil EllipticInvolution EllipticComponent

namespace EllipticBlockWeil

variable {I : Type} [Fintype I] {s : ℤˣ} {m : ℕ}

/-- Restore the determinant character on a single odd block. -/
private def corrected (g : Proper I s) (w : RealWeil) : OddSpace I ≃ₗ[ℂ] OddSpace I :=
  g.val.trans (LinearEquiv.smulOfNeZero ℂ _ (letter (orientation I s) w)
    (left_ne_zero_of_mul_eq_one (letter_sq _ _)))

private theorem corrected_apply (g : Proper I s) (w : RealWeil) (x : OddSpace I) :
    corrected g w x = letter (orientation I s) w • g.val x := rfl

private theorem corrected_mul (g h : Proper I s) (v w : RealWeil) (x : OddSpace I) :
    corrected (g * h) (v * w) x = corrected g v (corrected h w x) := by
  rw [corrected_apply, corrected_apply, corrected_apply, map_mul, map_smul, smul_smul]
  rfl

private theorem corrected_form (g : Proper I s) (w : RealWeil) (x y : OddSpace I) :
    EllipticInvolution.form ((s : ℤ) : ℂ) (corrected g w x) (corrected g w y) =
      EllipticInvolution.form ((s : ℤ) : ℂ) x y := by
  rw [corrected_apply, corrected_apply, form_smul, form_comm, form_smul, smul_smul,
    letter_sq, one_smul, form_comm]
  exact g.property.1 x y

private theorem corrected_det (g : Proper I s) (w : RealWeil) :
    LinearMap.det (corrected g w).toLinearMap = letter (orientation I s) w := by
  have hg : LinearEquiv.det g.val = 1 := g.property.2
  change LinearMap.det (letter (orientation I s) w • g.val.toLinearMap) = _
  rw [LinearMap.det_smul, ← LinearEquiv.coe_det, hg, Units.val_one, mul_one, dimension,
    pow_succ, pow_mul, sq, letter_sq, one_pow, one_mul]

variable (r : PairSigns m)

private theorem pairing_coords (x y : Space m ℂ) :
    pairing m (1 : ℂˣ) x y =
      EllipticInvolution.form ((r none : ℤ) : ℂ) (coords r x).1 (coords r y).1 +
      EllipticInvolution.form (((-r none : ℤˣ) : ℤ) : ℂ) (coords r x).2 (coords r y).2 := by
  have h : pairing m (1 : ℂˣ) x y = EllipticPlanes.cross (torusPairs m x) (torusPairs m y) := by
    rw [EllipticPlanes.cross, Fintype.sum_option]
    simp only [pairing, torusPairs, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Units.val_one]
    ring
  rw [h, split_cross r, Units.val_neg, Int.cast_neg]
  rfl

private theorem character_product {χ : RealWeil →* ℤˣ} (hj : χ j = (-1 : ℤˣ) ^ (m+1))
    (w : RealWeil) :
    letter (orientation (Pos r) (r none)) w * letter (orientation (NegIdx r) (-r none)) w =
      ((χ w : ℤ) : ℂ) := by
  rcases cases_complex_j w with h | h
  · rw [h, CompactBinary.complex_sign]
    simp [letter_apply, show (ofComplex w.complexPart).parity = false from rfl]
  · rw [h, map_mul χ, CompactBinary.complex_sign, one_mul, hj, ← product_orientation r]
    simp [letter_apply, show (ofComplex w.complexPart * j).parity = true from rfl]

/-- Transport the orthogonal sum from the two sign spaces. -/
private def operator (z : Factors r × RealWeil) : Space m ℂ ≃ₗ[ℂ] Space m ℂ :=
  ((coords r).trans ((corrected z.1.1 z.2).prodCongr (corrected z.1.2 z.2))).trans (coords r).symm

private theorem coords_operator (z : Factors r × RealWeil) (x : Space m ℂ) :
    coords r (operator r z x) = (corrected z.1.1 z.2 (coords r x).1,
      corrected z.1.2 z.2 (coords r x).2) := by
  rw [operator, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply]

private theorem operator_preserves (z : Factors r × RealWeil) (x y : Space m ℂ) :
    pairing m (1 : ℂˣ) (operator r z x) (operator r z y) = pairing m (1 : ℂˣ) x y := by
  rw [pairing_coords r, pairing_coords r x y, coords_operator, coords_operator]
  exact congrArg₂ (· + ·) (corrected_form _ _ _ _) (corrected_form _ _ _ _)

private def realization : Factors r × RealWeil →* full m (1 : ℂˣ) :=
  MonoidHom.mk' (fun z => ⟨operator r z, operator_preserves r z⟩) (by
    intro u v
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply (coords r).injective
    change coords r (operator r (u * v) x) = coords r (operator r u (operator r v x))
    rw [coords_operator, coords_operator, coords_operator]
    exact Prod.ext (corrected_mul _ _ _ _ _) (corrected_mul _ _ _ _ _))

private theorem det_realization {χ : RealWeil →* ℤˣ} (hj : χ j = (-1 : ℤˣ) ^ (m+1))
    (z : Factors r × RealWeil) :
    (det m (1 : ℂˣ) (realization r z)).val = ((χ z.2 : ℤ) : ℂ) := by
  change (LinearEquiv.det (operator r z)).val = _
  rw [LinearEquiv.coe_det]
  let a := (corrected z.1.1 z.2).toLinearMap
  let b := (corrected z.1.2 z.2).toLinearMap
  calc
    _ = LinearMap.det (a.prodMap b) := LinearMap.det_conj _ (coords r).symm
    _ = _ := by
      dsimp only [a, b]
      rw [LinearMap.det_prodMap, corrected_det, corrected_det, character_product r hj]

variable {r} {χ : RealWeil →* ℤˣ}

/-- On the kernel the Weil element is trivial, so the two factors act without scalars. -/
private theorem injective_lift (η : Lift r χ) (hp : ∀ z, (η z).right = z.2)
    (hρ : ∀ z, standard m χ (η z) = realization r z) : Function.Injective η := by
  apply (injective_iff_map_eq_one η).mpr
  intro z hz
  have hw : z.2 = 1 := by rw [← hp, hz]; rfl
  have h : realization r z = 1 := by rw [← hρ, hz, map_one]
  have fixed (x : OddSpace (Pos r) × OddSpace (NegIdx r)) :
      (z.1.1.val x.1, z.1.2.val x.2) = x := by
    have he := coords_operator r z ((coords r).symm x)
    change coords r ((realization r z).val ((coords r).symm x)) = _ at he
    rw [h, LinearEquiv.apply_symm_apply, corrected_apply, corrected_apply, hw,
      map_one, map_one, one_smul, one_smul] at he
    exact he.symm.trans ((coords r).apply_symm_apply x)
  refine Prod.ext (Prod.ext (Subtype.ext (LinearEquiv.ext fun x => ?_))
    (Subtype.ext (LinearEquiv.ext fun y => ?_))) hw
  · exact congrArg Prod.fst (fixed (x, 0))
  · exact congrArg Prod.snd (fixed (0, y))

end EllipticBlockWeil

open EllipticBlockWeil

/-- The two determinant-corrected blocks give an embedding over the real Weil group. -/
theorem realEllipticBlockWeil : RealEllipticBlockWeilStatement := by
  intro m r χ hj
  let p : Factors r × RealWeil →* RealWeil := MonoidHom.snd _ _
  let ψ := χ.comp p
  let ρ : OrthogonalImage m ψ := ⟨realization r, det_realization r hj⟩
  obtain ⟨e, he⟩ := (orthogonalSection m ψ).1
  obtain ⟨φ, hφ⟩ := e.surjective ρ
  have hrep : φ.toFull = realization r := (he φ).symm.trans (congrArg Subtype.val hφ)
  let q : (dual m ⋊[EvenOrthogonal.twist m ψ] (Factors r × RealWeil)) →*
      dual m ⋊[EvenOrthogonal.twist m χ] RealWeil :=
    SemidirectProduct.map (MonoidHom.id _) p (fun _ => rfl)
  let η : Lift r χ := q.comp φ.val
  have hp (z) : (η z).right = z.2 :=
    congrArg p (show (φ.val z).right = z from DFunLike.congr_fun φ.property z)
  have hρ (z) : standard m χ (η z) = realization r z := DFunLike.congr_fun hrep z
  refine ⟨η, injective_lift η hp hρ, hp, fun z x => ?_⟩
  rw [hρ]
  exact coords_operator r z x

end Langlands.Endoscopy.Real
