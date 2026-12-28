import Langlands.Endoscopy.Real.ProductRealRotationCone
import Langlands.Endoscopy.Real.RealEllipticSignedOrbit

/-! # The real special orbit of a signed exponent in the model chart -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle
open EllipticFiltration (Mat)
open EllipticKilling (algebra matrix)
open EllipticClifford (pairedTranspose pairedTranspose_mul pairedTranspose_matrix specialOrbit signedOrbit)
open EllipticFrame (frame differential pairs)
open EvenOrthogonal (Half Space)

variable {s : Shape} {m : ℕ} {z : PairSigns m} {k : s.I → ℕ} {d : ℝˣ} {e : Chart d z}
  (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) (a : Move s)

/-- Read the model chart in the order and with the axis exchanges of a signed move. -/
theorem exists_ordered_chart :
    ∃ (f : Chart d (planeSigns hn a z)) (L : ComplexChart f), ∀ (x : Space m ℂ) (i : Half m),
      E.coord x (planeOrder hn a i) =
        if a.2 (chamberOrder hn i) then (L.coord x i).swap else L.coord x i := by
  have hz : positivePlanes (planeSigns hn a z) = positivePlanes z := (placementSigns hn z a).property
  obtain ⟨j,J,_⟩ := (realEllipticStable.range E realEllipticComplexification
    realEllipticSignature (planeSigns hn a z)).mpr (by rw [hz]; exact ((realEllipticSignature m d).1 z).mp ⟨e⟩)
  obtain ⟨n,hn'⟩ := (planeChange_real_iff hn J E a 1).mpr ⟨rfl,1,map_one _⟩
  rw [map_one, mul_one] at hn'
  obtain ⟨L⟩ := realEllipticComplexification m d _ (j.conjugate n)
  have he : J.transition L = planeChange hn J E a := by
    apply ExtendsReal.eq _ hn'
    intro x
    rw [J.transition_real L rfl,Chart.conjugate_transport]
  refine ⟨_,L,fun x i => ?_⟩
  obtain ⟨y,rfl⟩ := (J.transition L).val.surjective x
  rw [J.transition_apply, he]
  change E.coord ((J.transition E).val ((chartMove hn J a).val y)) _ = _
  rw [J.transition_apply,chartMove_apply]

private def planeAxis (q : Bool) (i : Half m) : EvenOrthogonal.Index m := if q then .inr i else .inl i

variable {hn E a} {f : Chart d (planeSigns hn a z)} {L : ComplexChart f}
  (hL : ∀ (x : Space m ℂ) (i : Half m), E.coord x (planeOrder hn a i) =
    if a.2 (chamberOrder hn i) then (L.coord x i).swap else L.coord x i)

include hL in
private theorem ordered_column (ρ : ℂ) (i : Half m) (q : Bool) (j : EvenOrthogonal.Index m) :
    frame ρ L j (planeAxis q i) =
      frame ρ E j (planeAxis (xor q (a.2 (chamberOrder hn i))) (planeOrder hn a i)) := by
  have he : L.coord.symm (pairs m (Pi.single (planeAxis q i) 1)) =
      E.coord.symm (pairs m (Pi.single (planeAxis (xor q (a.2 (chamberOrder hn i))) (planeOrder hn a i)) 1)) := by
    apply E.coord.injective
    rw [LinearEquiv.apply_symm_apply]
    funext l
    obtain ⟨r,rfl⟩ := (planeOrder hn a).surjective l
    rw [hL,LinearEquiv.apply_symm_apply]
    by_cases h : r = i
    · subst r
      cases q <;> cases a.2 (chamberOrder hn i) <;> simp [planeAxis,pairs]
    · cases a.2 (chamberOrder hn r) <;> cases q <;> cases a.2 (chamberOrder hn i) <;>
        simp [planeAxis,pairs,h]
  rw [EllipticFrame.column,EllipticFrame.column,he]

private def entry (Q : Mat m) (T : algebra m) (i : EvenOrthogonal.Index m) : ℂ :=
  ∑ j, Q j i.swap * (matrix T * Q) j.swap i

private theorem entry_swap (Q : Mat m) (T : algebra m) (i : EvenOrthogonal.Index m) :
    entry Q T i.swap = -entry Q T i := by
  let A := pairedTranspose Q * (matrix T * Q)
  have h (l : EvenOrthogonal.Index m) : entry Q T l = A l l := by
    unfold entry A
    rw [Matrix.mul_apply]
    refine Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun j => ?_
    change _ = Q j.swap.swap l.swap * (matrix T * Q) j.swap l
    rw [Sum.swap_swap]
  have hs : pairedTranspose A = -A := by
    have hi : pairedTranspose (pairedTranspose Q) = Q := by
      ext j l
      simp [pairedTranspose]
    rw [show A = pairedTranspose Q * (matrix T * Q) from rfl,pairedTranspose_mul,
      pairedTranspose_mul,pairedTranspose_matrix,hi,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  rw [h,h]
  exact congrArg (fun M => M i i) hs

include hL in
private theorem ordered_entry (ρ : ℂ) (T : algebra m) (i : Half m) :
    entry (frame ρ L) T (.inl i) =
      if a.2 (chamberOrder hn i) then -entry (frame ρ E) T (.inl (planeOrder hn a i))
      else entry (frame ρ E) T (.inl (planeOrder hn a i)) := by
  have hp := ordered_column hL ρ i false
  have hm := ordered_column hL ρ i true
  cases h : a.2 (chamberOrder hn i)
  · simp only [h] at hp hm
    change ∀ j, frame ρ L j (.inl i) = frame ρ E j (.inl (planeOrder hn a i)) at hp
    change ∀ j, frame ρ L j (.inr i) = frame ρ E j (.inr (planeOrder hn a i)) at hm
    simp only [Bool.false_eq_true,ite_false,entry,Sum.swap_inl,Matrix.mul_apply,hp,hm]
  · simp only [h] at hp hm
    change ∀ j, frame ρ L j (.inl i) = frame ρ E j (.inr (planeOrder hn a i)) at hp
    change ∀ j, frame ρ L j (.inr i) = frame ρ E j (.inl (planeOrder hn a i)) at hm
    rw [ite_eq_left rfl,← entry_swap]
    simp only [entry,Sum.swap_inl,Sum.swap_inr,Matrix.mul_apply,hp,hm]

/-- Apply the signed integral exponent directly to the diagonal entries in the
model chart. The distinguished plane participates in the same way as the others. -/
def rotationDifferential (hn : s.NO = 2 * (m + 1)) (ρ : ℂ) (E : ComplexChart e)
    (ξ : Index s → ℤ) : Module.Dual ℂ (algebra m) where
  toFun T := ∑ i, (ξ (chamberOrder hn i) : ℂ) * entry (frame ρ E) T (.inl i)
  map_add' T T' := by
    unfold entry
    rw [show matrix (T + T') = matrix T + matrix T' from map_add LinearMap.toMatrix' T.val T'.val]
    simp only [add_mul,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c T := by
    unfold entry
    rw [show matrix (c • T) = c • matrix T from map_smul LinearMap.toMatrix' c T.val]
    simp only [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

include hL in
theorem Chamber.rotationDifferential_exponent (C : Chamber s k) (ρ : ℂ)
    (h0 : C.weight (chamberOrder hn none) = 0) :
    rotationDifferential hn ρ E (C.exponent a) = differential ρ L (fun i => (C.descending hn i : ℝ)) := by
  apply LinearMap.ext
  intro T
  change ∑ i, (C.exponent a (chamberOrder hn i) : ℂ) * entry (frame ρ E) T (.inl i) =
    ∑ i : Fin m, ((C.descending hn i : ℝ) : ℂ) * entry (frame ρ L) T (.inl (some i))
  rw [← Equiv.sum_comp (planeOrder hn a),Fintype.sum_option]
  have he (i : Half m) : chamberOrder hn (planeOrder hn a i) = a.1 (chamberOrder hn i) :=
    (chamberOrder hn).apply_symm_apply _
  simp only [he,exponent,Equiv.symm_apply_apply,h0,Nat.cast_zero,neg_zero,ite_self,Int.cast_zero,
    zero_mul,zero_add,Complex.ofReal_natCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ordered_entry hL,descending]
  cases a.2 (chamberOrder hn (some i)) <;> simp

/-- The orbit of the signed exponent in the original chart depends only on the
ordered signs and weights when the least weight is zero. -/
theorem Chamber.specialOrbit_exponent [NeZero m] (C : Chamber s k) (hn : s.NO = 2 * (m + 1))
    (E : ComplexChart e) (a : Move s) {ρ : ℂ} (hr : ρ ^ 2 = d.val)
    (hreal : star ρ = if Even m then -ρ else ρ) (h0 : C.weight (chamberOrder hn none) = 0) :
    specialOrbit (rotationDifferential hn ρ E (C.exponent a)) =
      signedOrbit (placementSigns hn z a).val (fun i => (C.descending hn i : ℝ)) := by
  obtain ⟨f,L,hL⟩ := exists_ordered_chart hn E a
  rw [rotationDifferential_exponent hL C ρ h0,EllipticClifford.specialOrbit_differential_eq hr hreal]
  rfl

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
