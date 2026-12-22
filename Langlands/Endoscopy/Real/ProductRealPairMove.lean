import Langlands.Endoscopy.Real.ProductRealOrthogonalTrace

/-! # Signed permutations on the standard space of an even orthogonal section -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open Weil.Archimedean TorusCocycle
open EvenOrthogonal (Space full pairing)

variable {s : Shape} {m : ℕ} (hn : s.NO = 2 * (m + 1))

/-- The hyperbolic pairs with coordinates in increasing chamber order. -/
def pairCoordinates (hn : s.NO = 2 * (m + 1)) : Space m ℂ ≃ₗ[ℂ] (Index s → ℂ × ℂ) :=
  (torusPairs m).trans (LinearEquiv.funCongrLeft ℂ (ℂ × ℂ) (chamberOrder hn).symm)

theorem pairCoordinates_apply (v : Space m ℂ) (i : EvenOrthogonal.Half m) :
    pairCoordinates hn v (chamberOrder hn i) = torusPairs m v i := by
  change torusPairs m v ((chamberOrder hn).symm (chamberOrder hn i)) = _
  rw [Equiv.symm_apply_apply]

private def cross (v w : ℂ × ℂ) := v.1 * w.2 + v.2 * w.1

private theorem pairing_coordinates (v w : Space m ℂ) :
    pairing m (1 : ℂˣ) v w = ∑ i, cross (pairCoordinates hn v i) (pairCoordinates hn w i) := by
  rw [← Equiv.sum_comp (chamberOrder hn)]
  simp only [pairCoordinates_apply]
  rw [Fintype.sum_option]
  simp only [pairing, cross, torusPairs, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Units.val_one]
  ring

private def exchange (b : Bool) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) :=
  if b then LinearEquiv.prodComm ℂ ℂ ℂ else LinearEquiv.refl ℂ _

private theorem exchange_apply (b : Bool) (v : ℂ × ℂ) : exchange b v = if b then v.swap else v := by
  cases b <;> rfl

private def moveOp (u : Move s) : (Index s → ℂ × ℂ) ≃ₗ[ℂ] (Index s → ℂ × ℂ) :=
  (LinearEquiv.piCongrRight fun i => exchange (u.2 i)).trans
    (LinearEquiv.funCongrLeft ℂ (ℂ × ℂ) u.1.symm)

private theorem moveOp_apply (u : Move s) (x : Index s → ℂ × ℂ) (i : Index s) :
    moveOp u x (u.1 i) = exchange (u.2 i) (x i) := by
  change exchange (u.2 (u.1.symm (u.1 i))) (x (u.1.symm (u.1 i))) = _
  rw [Equiv.symm_apply_apply]

/-- Exchange axes on the designated source planes and then permute the planes. -/
def pairMove (hn : s.NO = 2 * (m + 1)) (u : Move s) : full m (1 : ℂˣ) :=
  ⟨((pairCoordinates hn).trans (moveOp u)).trans (pairCoordinates hn).symm,by
    intro v w
    let g := ((pairCoordinates hn).trans (moveOp u)).trans (pairCoordinates hn).symm
    change pairing m (1 : ℂˣ) (g v) (g w) = pairing m (1 : ℂˣ) v w
    unfold g
    rw [pairing_coordinates hn, pairing_coordinates hn, ← Equiv.sum_comp u.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      moveOp_apply, moveOp_apply, exchange_apply, exchange_apply]
    cases u.2 i <;> simp [cross,add_comm]⟩

theorem pairMove_apply (u : Move s) (v : Space m ℂ) (i : Index s) :
    pairCoordinates hn ((pairMove hn u).val v) (u.1 i) =
      if u.2 i then (pairCoordinates hn v i).swap else pairCoordinates hn v i := by
  change pairCoordinates hn ((pairCoordinates hn).symm (moveOp u (pairCoordinates hn v))) _ = _
  rw [LinearEquiv.apply_symm_apply, moveOp_apply, exchange_apply]

private theorem det_exchange (b : Bool) :
    LinearMap.det (exchange b).toLinearMap = if b then (-1 : ℂ) else 1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, LinearEquiv.coe_coe, exchange_apply]
  cases b <;> simp

private def separatePairs (s : Shape) :
    (Index s → ℂ × ℂ) ≃ₗ[ℂ] ((Index s → ℂ) × (Index s → ℂ)) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem det_permute_pairs (p : Equiv.Perm (Index s)) :
    LinearMap.det (LinearEquiv.funCongrLeft ℂ (ℂ × ℂ) p).toLinearMap = 1 := by
  let P := (LinearEquiv.funCongrLeft ℂ ℂ p).toLinearMap
  have hp : LinearMap.det P = ((p.sign : ℤ) : ℂ) := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Index s))]
    have hm : LinearMap.toMatrix (Pi.basisFun ℂ (Index s)) (Pi.basisFun ℂ (Index s)) P =
        (1 : Matrix (Index s) (Index s) ℂ).submatrix p id := by
      ext i j
      simp [P, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hm, Matrix.det_permute, Matrix.det_one, mul_one]
  rw [← LinearMap.det_conj _ (separatePairs s)]
  change LinearMap.det (LinearMap.prodMap P P) = 1
  rw [LinearMap.det_prodMap, hp]
  rcases Int.units_eq_one_or p.sign with h|h <;> simp [h]

theorem det_pairMove (u : Move s) : (EvenOrthogonal.det m (1 : ℂˣ) (pairMove hn u)).val =
    flips u := by
  change (LinearEquiv.det ((pairMove hn u).val)).val = _
  have he : (pairCoordinates hn).toLinearMap ∘ₗ (pairMove hn u).val.toLinearMap ∘ₗ
      (pairCoordinates hn).symm.toLinearMap = (moveOp u).toLinearMap := by
    apply LinearMap.ext
    intro v
    change pairCoordinates hn ((pairCoordinates hn).symm (moveOp u
      (pairCoordinates hn ((pairCoordinates hn).symm v)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  rw [LinearEquiv.coe_det, ← LinearMap.det_conj _ (pairCoordinates hn), he]
  change LinearMap.det ((LinearEquiv.funCongrLeft ℂ (ℂ × ℂ) u.1.symm).toLinearMap ∘ₗ
    LinearMap.piMap (fun i : Index s => (exchange (u.2 i)).toLinearMap)) = _
  rw [LinearMap.det_comp, det_permute_pairs, one_mul,
    Correspondence.AssemblyDeterminant.det_piMap_fin]
  exact Finset.prod_congr rfl fun i _ => det_exchange _

variable {χ : RealWeil →* ℤˣ} {f : EllipticLift m χ} (hf : IsEllipticLift f)

/-- After the half-sum shift the two scale factors have exponents `e i` and `-e i`. -/
theorem pairCoordinates_action (e : Index s → ℤ) (w : RealWeil) (v : Space m ℂ) (i : Index s) :
    pairCoordinates hn ((((ofWeights e).composed hn hf).toFull w).val v) i =
      pairScale (Circle.toUnits (CircleCocycle.ratio w.complexPart ^ e i))
        (if w.parity then (pairCoordinates hn v i).swap else pairCoordinates hn v i) := by
  obtain ⟨j,rfl⟩ := (chamberOrder hn).surjective i
  rw [pairCoordinates_apply, pairCoordinates_apply]
  let z := CircleCocycle.ratio w.complexPart
  have ht : torusBase e (axis (chamberOrder hn j) z) * planeCharacter (torusRho m j) w.complexPart =
      Circle.toUnits (z ^ e (chamberOrder hn j)) := by
    rw [torusBase_axis, chamberOrder_rho, zpow_sub, ← div_eq_mul_inv, map_div, zpow_natCast, map_pow,
      show Circle.toUnits z = w.complexPart / star w.complexPart from Units.ext rfl]
    exact div_mul_cancel _ _
  change torusPairs m ((EvenOrthogonal.standard m χ
    (f ((ofWeights e).elliptic (chamberOrder hn) w))).val v) j = _
  rw [hf.2]
  change pairScale (torusBase e (axis (chamberOrder hn j) z))
    (twoDimensionalAction (planeCharacter (torusRho m j)) w (torusPairs m v j)) =
      pairScale (Circle.toUnits (z ^ e (chamberOrder hn j))) _
  rw [← ht, twoDimensionalAction_apply, planeCharacter_star, planeCharacter_neg_one]
  cases w.parity <;> simp [pairScale, mul_assoc, mul_comm, mul_left_comm]

theorem pairMove_intertwines {k : s.I → ℕ} (C : Chamber s k) (u : Move s) (w : RealWeil) :
    pairMove hn u * ((ofWeights C.ordered).composed hn hf).toFull w =
      ((ofWeights (C.exponent u)).composed hn hf).toFull w * pairMove hn u := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  apply (pairCoordinates hn).injective
  funext j
  obtain ⟨i,rfl⟩ := u.1.surjective j
  change pairCoordinates hn ((pairMove hn u).val
    ((((ofWeights C.ordered).composed hn hf).toFull w).val v)) (u.1 i) =
      pairCoordinates hn ((((ofWeights (C.exponent u)).composed hn hf).toFull w).val
        ((pairMove hn u).val v)) (u.1 i)
  rw [pairMove_apply, pairCoordinates_action, pairCoordinates_action, pairMove_apply]
  simp only [Chamber.exponent, Equiv.symm_apply_apply, Chamber.ordered]
  cases u.2 i <;> cases w.parity <;> simp [pairScale,zpow_neg]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
