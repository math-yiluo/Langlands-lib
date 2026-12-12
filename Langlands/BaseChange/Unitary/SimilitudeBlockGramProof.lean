import Langlands.BaseChange.Unitary.SimilitudeBlockGramRealization
import Langlands.BaseChange.Unitary.SimilitudeAdjointEntries
import Langlands.Group.GL.BlockLeviPart
import Langlands.LinearAlgebra.EpsilonHermitian.Witt
import Langlands.Shimura.Unitary.AntidiagonalCartan

/-! # Gram matrices of block-diagonal frames -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open Matrix Langlands.Shimura

namespace Langlands.BaseChange.Unitary.SimilitudeModel

universe u v r

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

private theorem mem_ambientStandardLevi_iff (P : StandardLeviShape C.unitary) (a : C.H) :
    a ∈ C.ambientStandardLevi P ↔
      ∀ w i j, (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock j →
        a.val w i j = 0 := by
  have hindex (w : C.unitary.W) (i : Fin (P.blocks w).length) (x : Fin ((P.blocks w).size i)) :
      (P.blocks w).coordinateBlock ((P.blocks w).index i x) = i :=
    congrArg Sigma.fst ((P.blocks w).indexEquiv.symm_apply_apply ⟨i, x⟩)
  change (∀ w, w ∈ Set.univ →
      MulEquiv.piUnits a w ∈ (P.blocks w).leviSubgroup (C.unitary.B w)) ↔ _
  constructor
  · intro ha w i j hij
    let B := P.blocks w
    obtain ⟨⟨k, x⟩, rfl⟩ := B.indexEquiv.surjective i
    obtain ⟨⟨l, y⟩, rfl⟩ := B.indexEquiv.surjective j
    have hkl : k ≠ l := by
      intro he
      apply hij
      change (P.blocks w).coordinateBlock ((P.blocks w).index k x) =
        (P.blocks w).coordinateBlock ((P.blocks w).index l y)
      rw [hindex w k x, hindex w l y, he]
    exact (mem_leviSubgroup_iff_offBlock_eq_zero B _).1 (ha w (Set.mem_univ _)) k l x y hkl
  · intro ha w _
    refine (mem_leviSubgroup_iff_offBlock_eq_zero (P.blocks w) _).2 fun i j x y hij => ?_
    apply ha w ((P.blocks w).index i x) ((P.blocks w).index j y)
    rwa [hindex w i x, hindex w j y]

private def coordinateMask (p : C.unitary.W → Fin n → Prop) : C.unitary.R := by
  classical
  exact fun w => Matrix.diagonal fun i => if p w i then 1 else 0

private theorem mask_mul_self (p : C.unitary.W → Fin n → Prop) :
    C.coordinateMask p * C.coordinateMask p = C.coordinateMask p := by
  classical
  funext w
  let d : Fin n → C.unitary.B w := fun i => if p w i then 1 else 0
  change Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : p w i <;> simp [d, hi]

private theorem mask_mul_eq_zero (p q : C.unitary.W → Fin n → Prop)
    (hpq : ∀ w i, p w i → ¬ q w i) :
    C.coordinateMask p * C.coordinateMask q = 0 := by
  classical
  funext w
  let d : Fin n → C.unitary.B w := fun i => if p w i then 1 else 0
  let e : Fin n → C.unitary.B w := fun i => if q w i then 1 else 0
  change Matrix.diagonal d * Matrix.diagonal e = 0
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1
  funext i
  by_cases hi : p w i
  · simp [d, e, hi, hpq w i hi]
  · simp [d, hi]

private theorem adjoint_coordinateMask (p : C.unitary.W → Fin n → Prop) :
    C.adjoint (C.coordinateMask p) = C.coordinateMask (fun w i => p (C.unitary.bar w) i.rev) := by
  classical
  ext w i j
  rw [C.adjoint_entry]
  change C.unitary.c w (Matrix.diagonal (fun k => if p (C.unitary.bar w) k then 1 else 0)
    j.rev i.rev) = Matrix.diagonal (fun k => if p (C.unitary.bar w) k.rev then 1 else 0) i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    split <;> simp_all
  · have hne : j.rev ≠ i.rev := fun he => hij (Fin.rev_injective he.symm)
    rw [Matrix.diagonal_apply_ne _ hne,
      Matrix.diagonal_apply_ne _ hij, map_zero]

private theorem mask_commute (P : StandardLeviShape C.unitary)
    (p : C.unitary.W → Fin n → Prop)
    (hp : ∀ w i j, (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j →
      (p w i ↔ p w j))
    (a : C.H) (ha : a ∈ C.ambientStandardLevi P) :
    Commute (C.coordinateMask p) a.val := by
  classical
  ext w i j
  let d : Fin n → C.unitary.B w := fun k => if p w k then 1 else 0
  change (Matrix.diagonal d * a.val w) i j = (a.val w * Matrix.diagonal d) i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j
  · by_cases hi : p w i
    · simp [d, hi, (hp w i j hij).1 hi]
    · simp [d, hi, (hp w i j hij).not.mp hi]
  · rw [(C.mem_ambientStandardLevi_iff P a).1 ha w i j hij, mul_zero, zero_mul]

private def patch {R : Type*} [Ring R] (p a : R) : R := p * a + (1 - p)

private theorem patch_mul_same {R : Type*} [Ring R] {p a b : R}
    (hp : p * p = p) (ha : Commute p a) :
    patch p a * patch p b = patch p (a * b) := by
  have hap : p * a * p = p * a := by
    rw [mul_assoc, ← ha.eq, ← mul_assoc, hp]
  calc
    _ = p * a * p * b + (p * a - p * a * p) +
        (p * b - p * p * b) + (1 - p - p + p * p) := by unfold patch; noncomm_ring
    _ = _ := by rw [hap, hp]; unfold patch; noncomm_ring

private theorem patch_mul_disjoint {R : Type*} [Ring R] {p q a : R}
    (hpq : p * q = 0) (hqa : Commute q a) :
    patch p a * patch q a = patch (p + q) a := by
  have hpaq : p * a * q = 0 := by
    rw [mul_assoc, ← hqa.eq, ← mul_assoc, hpq, zero_mul]
  calc
    _ = (p * a * q) * a - p * a * q - (p * q) * a + p * q + (p + q) * a +
        (1 - (p + q)) := by unfold patch; noncomm_ring
    _ = _ := by rw [hpaq, hpq]; unfold patch; noncomm_ring

private def patchUnit (P : StandardLeviShape C.unitary) (p : C.unitary.W → Fin n → Prop)
    (hp : ∀ w i j, (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j →
      (p w i ↔ p w j))
    (a : C.H) (ha : a ∈ C.ambientStandardLevi P) :
    C.H where
  val := patch (C.coordinateMask p) a.val
  inv := patch (C.coordinateMask p) (a⁻¹ : C.H).val
  val_inv := by
    have h : a.val * (a⁻¹ : C.H).val = 1 := a.val_inv
    rw [patch_mul_same (C.mask_mul_self p) (C.mask_commute P p hp a ha), h]
    simp [patch]
  inv_val := by
    have h : (a⁻¹ : C.H).val * a.val = 1 := a.inv_val
    rw [patch_mul_same (C.mask_mul_self p)
      (C.mask_commute P p hp a⁻¹ ((C.ambientStandardLevi P).inv_mem ha)), h]
    simp [patch]

private theorem patchUnit_mem (P : StandardLeviShape C.unitary) (p : C.unitary.W → Fin n → Prop)
    (hp : ∀ w i j, (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j →
      (p w i ↔ p w j))
    (a : C.H) (ha : a ∈ C.ambientStandardLevi P) :
    C.patchUnit P p hp a ha ∈ C.ambientStandardLevi P := by
  classical
  refine (C.mem_ambientStandardLevi_iff _ _).2 fun w i j hij => ?_
  have hne : i ≠ j := fun he => hij (congrArg (P.blocks w).coordinateBlock he)
  let d : Fin n → C.unitary.B w := fun k => if p w k then 1 else 0
  change (Matrix.diagonal d * a.val w) i j +
    ((1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) i j -
      Matrix.diagonal d i j) = 0
  rw [Matrix.diagonal_mul, (C.mem_ambientStandardLevi_iff P a).1 ha w i j hij,
    Matrix.one_apply_ne hne, Matrix.diagonal_apply_ne _ hne]
  simp

private theorem exists_fixedBlockGram (P : StandardLeviShape C.unitary) (h : C.H)
    (hGram : C.frameGram h ∈ C.ambientStandardLevi P) :
    ∃ (e : C.unitary.W → Fin n → Prop) (k : C.H), k ∈ C.ambientStandardLevi P ∧
      (∀ w i, e w i → C.unitary.bar w = w) ∧
      (∀ w i j, e w i → e w j → (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j) ∧
      (∀ w i j, (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j →
        (e w i ↔ e w j)) ∧
      (∀ w i, e (C.unitary.bar w) i.rev ↔ e w i) ∧
      (C.frameGram (h * k⁻¹)).val = patch (C.coordinateMask e) (C.frameGram h).val := by
  classical
  let : Fintype C.unitary.W := Fintype.ofFinite _
  let label := Fintype.equivFin (Σ w : C.unitary.W, Fin (P.blocks w).length)
  let a := C.frameGram h
  let block (w : C.unitary.W) (i : Fin n) : Σ w, Fin (P.blocks w).length :=
    ⟨w, (P.blocks w).coordinateBlock i⟩
  let p (w : C.unitary.W) (i : Fin n) : Prop :=
    label (block w i) < label (block (C.unitary.bar w) i.rev)
  let q (w : C.unitary.W) (i : Fin n) : Prop :=
    label (block (C.unitary.bar w) i.rev) < label (block w i)
  let e (w : C.unitary.W) (i : Fin n) : Prop :=
    label (block w i) = label (block (C.unitary.bar w) i.rev)
  have hBlock (w : C.unitary.W) (i j : Fin n)
      (hij : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j) :
      block w i = block w j ∧ block (C.unitary.bar w) i.rev = block (C.unitary.bar w) j.rev := by
    have hrev : (P.blocks (C.unitary.bar w)).coordinateBlock i.rev =
        (P.blocks (C.unitary.bar w)).coordinateBlock j.rev := by
      rw [P.reverseBlocks w]
      exact ((P.blocks w).coordinateBlock_reverse_rev_eq_iff i j).2 hij
    exact ⟨congrArg (Sigma.mk w) hij, congrArg (Sigma.mk (C.unitary.bar w)) hrev⟩
  have hp (w : C.unitary.W) (i j : Fin n)
      (hij : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j) :
      p w i ↔ p w j := by
    rcases hBlock w i j hij with ⟨h₁, h₂⟩
    simp only [p, h₁, h₂]
  have hq (w : C.unitary.W) (i j : Fin n)
      (hij : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j) :
      q w i ↔ q w j := by
    rcases hBlock w i j hij with ⟨h₁, h₂⟩
    simp only [q, h₁, h₂]
  have he (w : C.unitary.W) (i j : Fin n)
      (hij : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j) :
      e w i ↔ e w j := by
    rcases hBlock w i j hij with ⟨h₁, h₂⟩
    simp only [e, h₁, h₂]
  have hField (w : C.unitary.W) (i : Fin n) (hi : e w i) :
      C.unitary.bar w = w :=
    (congrArg Sigma.fst (label.injective hi)).symm
  have hFixedIndex (w : C.unitary.W) (i : Fin n) (hi : e w i) :
      ((P.blocks w).coordinateBlock i).val = ((P.blocks w).coordinateBlock i).rev.val := by
    have ht := congrArg (fun x : Σ w, Fin (P.blocks w).length => x.2.val) (label.injective hi)
    change ((P.blocks w).coordinateBlock i).val =
      ((P.blocks (C.unitary.bar w)).coordinateBlock i.rev).val at ht
    have hShape := congrArg (fun B : GeneralLinear.BlockShape n => (B.coordinateBlock i.rev).val)
      (P.reverseBlocks w)
    rw [hShape, (P.blocks w).coordinateBlock_reverse_rev] at ht
    exact ht
  have hUnique (w : C.unitary.W) (i j : Fin n) (hi : e w i) (hj : e w j) :
      (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j := by
    have hi' := hFixedIndex w i hi
    have hj' := hFixedIndex w j hj
    rw [Fin.val_rev] at hi' hj'
    apply Fin.ext
    omega
  have heRev (w : C.unitary.W) (i : Fin n) : e (C.unitary.bar w) i.rev ↔ e w i := by
    simp only [e, C.unitary.bar_involutive w, Fin.rev_rev, eq_comm]
  have hpRev : (fun w i => p (C.unitary.bar w) i.rev) = q := by
    funext w i
    simp only [p, q, C.unitary.bar_involutive w, Fin.rev_rev]
  have hMasks : C.coordinateMask q + C.coordinateMask e + C.coordinateMask p = 1 := by
    ext w i j
    let d (s : C.unitary.W → Fin n → Prop) : Fin n → C.unitary.B w :=
      fun i => if s w i then 1 else 0
    change Matrix.diagonal (d q) i j + Matrix.diagonal (d e) i j + Matrix.diagonal (d p) i j =
      (1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d, p, q, e]
      rcases lt_trichotomy (label (block w i)) (label (block (C.unitary.bar w) i.rev)) with
        hlt | heq | hgt
      · simp [hlt, hlt.ne, hlt.not_gt]
      · simp [heq]
      · simp [hgt, hgt.ne.symm, hgt.not_gt]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hqe : C.coordinateMask q * C.coordinateMask e = 0 :=
    C.mask_mul_eq_zero _ _ fun _ _ hlt heq => (ne_of_lt hlt) heq.symm
  have hqp : C.coordinateMask q * C.coordinateMask p = 0 :=
    C.mask_mul_eq_zero _ _ fun _ _ hlt => not_lt_of_gt hlt
  have hep : C.coordinateMask e * C.coordinateMask p = 0 :=
    C.mask_mul_eq_zero _ _ fun _ _ heq hlt => (ne_of_lt hlt) heq
  have hAdjA : C.adjoint a.val = a.val := by
    change C.adjoint (C.adjoint h.val * h.val) = C.adjoint h.val * h.val
    rw [C.adjoint.apply_mul, C.adjoint.apply_apply]
  let k := C.patchUnit P p hp a hGram
  have hAdjK : (C.adjoint.units k).val = patch (C.coordinateMask q) a.val := by
    change C.adjoint (patch (C.coordinateMask p) a.val) = _
    have hAdjP := (C.adjoint_coordinateMask p).trans (congrArg C.coordinateMask hpRev)
    have hComm := C.mask_commute P q hq a hGram
    unfold patch
    rw [C.adjoint.apply_add, C.adjoint.apply_mul, hAdjA, hAdjP, ← hComm.eq]
    have hSub : C.adjoint (1 - C.coordinateMask p) = 1 - C.coordinateMask q := by
      change C.adjoint.linear (1 - C.coordinateMask p) = 1 - C.coordinateMask q
      rw [map_sub]
      exact congrArg₂ (· - ·) C.adjoint.apply_one hAdjP
    rw [hSub]
  have hAQ : (C.adjoint.units k).val * patch (C.coordinateMask e) a.val * k.val = a.val := by
    change (C.adjoint.units k).val * patch (C.coordinateMask e) a.val *
      patch (C.coordinateMask p) a.val = _
    have hsep : (C.coordinateMask q + C.coordinateMask e) * C.coordinateMask p = 0 := by
      rw [add_mul, hqp, hep, add_zero]
    rw [hAdjK, patch_mul_disjoint hqe (C.mask_commute P e he a hGram),
      patch_mul_disjoint hsep (C.mask_commute P p hp a hGram), hMasks]
    simp [patch]
  refine ⟨e, k, C.patchUnit_mem P p hp a hGram, hField, hUnique, he, heRev, ?_⟩
  change (C.adjoint.units (h * k⁻¹) * (h * k⁻¹)).val = _
  rw [C.adjoint.units_mul, C.adjoint.units_inv]
  change ((C.adjoint.units k)⁻¹ : C.H).val * (C.adjoint.units h).val *
    (h.val * (k⁻¹ : C.H).val) = patch (C.coordinateMask e) a.val
  rw [show ((C.adjoint.units k)⁻¹ : C.H).val * (C.adjoint.units h).val *
    (h.val * (k⁻¹ : C.H).val) = ((C.adjoint.units k)⁻¹ : C.H).val *
      a.val * (k⁻¹ : C.H).val from by
    change _ = _ * ((C.adjoint.units h).val * h.val) * _
    noncomm_ring]
  calc
    _ = (((C.adjoint.units k)⁻¹ : C.H).val * (C.adjoint.units k).val) *
        patch (C.coordinateMask e) a.val * (k.val * (k⁻¹ : C.H).val) := by
      conv_lhs => rw [← hAQ]
      noncomm_ring
    _ = _ := by
      rw [show ((C.adjoint.units k)⁻¹ : C.H).val * (C.adjoint.units k).val = 1 from
        (C.adjoint.units k).inv_val, show k.val * (k⁻¹ : C.H).val = 1 from k.val_inv,
        one_mul, mul_one]

section FixedComponent

variable {K : Type*} [Field K] (c : K →+* K) (hc : Function.Involutive c)

private def antidiagonalForm :
    EpsilonHermitianForm (Langlands.RingInvo.ofInvolutive c hc) 1 (Fin n → K) where
  toFun x y := ∑ i, x i * c (y i.rev)
  map_add_left' x y z := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul_left' a x y := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  conj_swap' x y := by
    simp only [Units.val_one, Int.cast_one, one_mul, Langlands.RingInvo.conj_ofInvolutive, map_sum]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, map_mul]
    rw [hc (y i), mul_comm]

private theorem antidiagonalForm_single (x : Fin n → K) (i : Fin n) :
    antidiagonalForm c hc x (Pi.single i.rev 1) = x i := by
  change (∑ j, x j * c ((Pi.single i.rev 1 : Fin n → K) j.rev)) = x i
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hji
    rw [Pi.single_eq_of_ne (fun he => hji (Fin.rev_injective he)), map_zero, mul_zero]

private theorem antidiagonalForm_nondegenerate : (antidiagonalForm (n := n) c hc).Nondegenerate := by
  intro x hx
  funext i
  exact (antidiagonalForm_single c hc x i).symm.trans (hx (Pi.single i.rev 1))

private theorem antidiagonalForm_adjoint (A : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    antidiagonalForm c hc (A *ᵥ x) y =
      antidiagonalForm c hc x (AntidiagonalCartan.adjoint Fin.revPerm c A *ᵥ y) := by
  change (∑ i, (∑ j, A i j * x j) * c (y i.rev)) =
    ∑ j, x j * c (∑ k, c (A k.rev j.rev.rev) * y k)
  have hcc (t : K) : c (c t) = t := hc t
  simp_rw [Fin.rev_rev, map_sum, map_mul, hcc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  ring

include hc in
private theorem exists_componentFrame [CharZero K] (e : Fin n → Prop)
    (he : ∀ i, e i.rev ↔ e i) (x : (Matrix (Fin n) (Fin n) K)ˣ)
    (hx : ∀ j, ¬ e j → ∀ i, (AntidiagonalCartan.adjoint Fin.revPerm c x.val * x.val) i j =
      (1 : Matrix (Fin n) (Fin n) K) i j) :
    ∃ k : (Matrix (Fin n) (Fin n) K)ˣ,
      (∀ i j, i ≠ j → (¬ e i ∨ ¬ e j) → k.val i j = 0) ∧
      AntidiagonalCartan.adjoint Fin.revPerm c k.val * k.val =
        AntidiagonalCartan.adjoint Fin.revPerm c x.val * x.val := by
  classical
  let H := antidiagonalForm (n := n) c hc
  have hH := antidiagonalForm_nondegenerate (n := n) c hc
  let U : Submodule K (Fin n → K) := Submodule.pi {i | e i} fun _ => ⊥
  have hU (z : U) (j : Fin n) (hj : e j) : z.val j = 0 :=
    (Submodule.mem_pi.mp z.property) j hj
  let G := AntidiagonalCartan.adjoint Fin.revPerm c x.val * x.val
  have hG (z : U) : G *ᵥ z.val = z.val := by
    calc
      G *ᵥ z.val = (1 : Matrix (Fin n) (Fin n) K) *ᵥ z.val := by
        funext i
        change (∑ j, G i j * z.val j) = ∑ j, (1 : Matrix (Fin n) (Fin n) K) i j * z.val j
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : e j
        · rw [hU z j hj, mul_zero, mul_zero]
        · exact congrArg (· * z.val j) (hx j hj i)
      _ = _ := Matrix.one_mulVec _
  let toLinear : (Matrix (Fin n) (Fin n) K)ˣ ≃* ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  let σ : U →ₗ[K] (Fin n → K) := (toLinear x).toLinearMap.comp U.subtype
  have hσ : Function.Injective σ := (toLinear x).injective.comp Subtype.val_injective
  have hσH (v w : U) : H (σ v) (σ w) = H v.val w.val := by
    change H (x.val *ᵥ v.val) (x.val *ᵥ w.val) = _
    rw [antidiagonalForm_adjoint, Matrix.mulVec_mulVec]
    exact congrArg (H v.val) (hG w)
  obtain ⟨g, hg⟩ := EpsilonHermitianForm.exists_isometry_extend_of_injective hH U σ hσ hσH
  let k := toLinear.symm ((toLinear x).trans g.val.symm)
  have hk (z : Fin n → K) : k.val *ᵥ z = g.val.symm (x.val *ᵥ z) := by
    change toLinear k z = _
    rw [toLinear.apply_symm_apply]
    rfl
  have hkH (v w : Fin n → K) :
      H (k.val *ᵥ v) (k.val *ᵥ w) = H (x.val *ᵥ v) (x.val *ᵥ w) := by
    rw [hk, hk]
    exact H.isometryGroup_apply g⁻¹ _ _
  have hkU (z : U) : k.val *ᵥ z.val = z.val := by
    rw [hk]
    change g.val.symm (σ z) = z.val
    rw [← hg z, g.val.symm_apply_apply]
  have hUnit (j : Fin n) (hj : ¬ e j) : Pi.single j (1 : K) ∈ U := by
    refine Submodule.mem_pi.mpr fun i hi => ?_
    have hne : i ≠ j := fun heq => hj (heq ▸ hi)
    change (Pi.single j 1 : Fin n → K) i = 0
    rw [Pi.single_eq_of_ne hne]
  have hkUnit (j : Fin n) (hj : ¬ e j) : k.val *ᵥ Pi.single j 1 = Pi.single j 1 :=
    hkU ⟨_, hUnit j hj⟩
  refine ⟨k, ?_, ?_⟩
  · intro i j hij h
    rcases h with hi | hj
    · have hrev : ¬ e i.rev := (he i).not.mpr hi
      have h := hkH (Pi.single j 1) (Pi.single i.rev 1)
      rw [hkUnit i.rev hrev, antidiagonalForm_adjoint c hc x.val, Matrix.mulVec_mulVec,
        hG (⟨Pi.single i.rev 1, hUnit i.rev hrev⟩ : U)] at h
      rw [antidiagonalForm_single c hc, antidiagonalForm_single c hc,
        Matrix.mulVec_single_one] at h
      rwa [Pi.single_eq_of_ne hij] at h
    · have h := congrFun (hkUnit j hj) i
      rw [Matrix.mulVec_single_one] at h
      rwa [Pi.single_eq_of_ne hij] at h
  · apply Matrix.mulVec_injective
    funext w
    apply hH.ext_right
    intro v
    simpa only [H, antidiagonalForm_adjoint c hc k.val v (k.val *ᵥ w),
      antidiagonalForm_adjoint c hc x.val v (x.val *ᵥ w), Matrix.mulVec_mulVec] using hkH v w

end FixedComponent

/-- A standard block Levi realizes every block-diagonal Gram matrix in the ambient
orbit of the standard form. -/
theorem similitudeBlockGramRealization : C.SimilitudeBlockGramRealization := by
  classical
  intro P h hGram
  obtain ⟨e, k₀, hk₀, heField, heUnique, heBlock, heRev, hPatch⟩ :=
    C.exists_fixedBlockGram P h hGram
  let x := h * k₀⁻¹
  have hColumn (w : C.unitary.W) (j : Fin n) (hj : ¬ e w j) (i : Fin n) :
      (C.frameGram x).val w i j = (1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) i j := by
    change (C.frameGram (h * k₀⁻¹)).val w i j = _
    rw [hPatch]
    let d : Fin n → C.unitary.B w := fun a => if e w a then 1 else 0
    change (Matrix.diagonal d * (C.frameGram h).val w) i j +
      ((1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) i j - Matrix.diagonal d i j) = _
    rw [Matrix.diagonal_mul]
    by_cases hi : e w i
    · have hBlock : (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock j :=
        fun heq => hj ((heBlock w i j heq).mp hi)
      have hne : i ≠ j := fun heq => hBlock (congrArg (P.blocks w).coordinateBlock heq)
      rw [(C.mem_ambientStandardLevi_iff P _).mp hGram w i j hBlock, mul_zero, zero_add,
        Matrix.diagonal_apply_ne _ hne, sub_zero]
    · simp [Matrix.diagonal_apply, d, hi]
  have hAdj (w : C.unitary.W) (hw : C.unitary.bar w = w) (A : C.unitary.R) :
      C.adjoint A w = AntidiagonalCartan.adjoint Fin.revPerm
        (C.unitary.fixedConj w hw).toRingHom (A w) := by
    have hcast (a b : Fin n) :
        C.unitary.c w (A (C.unitary.bar w) a b) = C.unitary.fixedConj w hw (A w a b) := by
      have h (z : C.unitary.W) (hz : z = w) :
          (RingEquiv.cast hz.symm : C.unitary.B w ≃+* C.unitary.B z) (A w a b) = A z a b := by
        subst hz
        rfl
      change _ = C.unitary.c w ((RingEquiv.cast hw.symm) (A w a b))
      rw [h _ hw]
    ext i j
    rw [C.adjoint_entry, hcast, AntidiagonalCartan.adjoint_apply]
    rfl
  have hFrames (w : C.unitary.W) : ∃ k : (Matrix (Fin n) (Fin n) (C.unitary.B w))ˣ,
      (∀ i j, (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock j →
        k.val i j = 0) ∧
      (¬ (∃ i, e w i) → k = 1) ∧
      ∀ i (hi : e w i), AntidiagonalCartan.adjoint Fin.revPerm
        (C.unitary.fixedConj w (heField w i hi)).toRingHom k.val * k.val =
          (C.frameGram x).val w := by
    by_cases he : ∃ i, e w i
    · obtain ⟨i₀, hi₀⟩ := he
      have hw := heField w i₀ hi₀
      let c := (C.unitary.fixedConj w hw).toRingHom
      have hc : Function.Involutive c := by
        intro t
        let A : C.unitary.R := Pi.single w (Matrix.of fun _ _ => t)
        have h := congrArg (fun B : C.unitary.R => B w i₀ i₀) (C.adjoint.apply_apply A)
        change C.adjoint (C.adjoint A) w i₀ i₀ = A w i₀ i₀ at h
        rw [hAdj w hw, AntidiagonalCartan.adjoint_apply, hAdj w hw,
          AntidiagonalCartan.adjoint_apply] at h
        simpa [A, c] using h
      let xw := MulEquiv.piUnits x w
      have hGramAt : AntidiagonalCartan.adjoint Fin.revPerm c xw.val * xw.val =
          (C.frameGram x).val w := by
        change AntidiagonalCartan.adjoint Fin.revPerm c (x.val w) * x.val w =
          C.adjoint x.val w * x.val w
        rw [hAdj w hw]
      have heAt (i : Fin n) : e w i.rev ↔ e w i := by
        simpa only [hw] using heRev w i
      obtain ⟨k, hkOff, hkGram⟩ := exists_componentFrame c hc (e w) heAt xw (by
        rw [hGramAt]
        exact hColumn w)
      refine ⟨k, ?_, fun h => (h ⟨i₀, hi₀⟩).elim, fun _ _ => hkGram.trans hGramAt⟩
      intro i j hij
      apply hkOff i j (fun heq => hij (congrArg (P.blocks w).coordinateBlock heq))
      by_cases hi : e w i
      · exact Or.inr fun hj => hij (heUnique w i j hi hj)
      · exact Or.inl hi
    · refine ⟨1, ?_, fun _ => rfl, fun i hi => (he ⟨i, hi⟩).elim⟩
      intro i j hij
      exact Matrix.one_apply_ne fun heq => hij (congrArg (P.blocks w).coordinateBlock heq)
  choose k hk using hFrames
  let l : C.H := MulEquiv.piUnits.symm k
  have hl : l ∈ C.ambientStandardLevi P := (C.mem_ambientStandardLevi_iff _ _).mpr
    fun w => (hk w).1
  have hlGram : C.frameGram l = C.frameGram x := by
    apply Units.ext
    funext w
    change C.adjoint l.val w * (k w).val = (C.frameGram x).val w
    by_cases he : ∃ i, e w i
    · obtain ⟨i, hi⟩ := he
      rw [hAdj w (heField w i hi)]
      exact (hk w).2.2 i hi
    · have heBar : ¬ (∃ i, e (C.unitary.bar w) i) := by
        rintro ⟨i, hi⟩
        apply he
        exact ⟨i.rev, (heRev w i.rev).mp (by simpa only [Fin.rev_rev] using hi)⟩
      have hlBar : l.val (C.unitary.bar w) = 1 :=
        congrArg Units.val ((hk (C.unitary.bar w)).2.1 heBar)
      have hlAdj : C.adjoint l.val w = 1 := by
        ext i j
        rw [C.adjoint_entry, hlBar]
        by_cases hij : i = j
        · subst j
          simp
        · have hne : j.rev ≠ i.rev := fun heq => hij (Fin.rev_injective heq.symm)
          rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hij, map_zero]
      rw [hlAdj, (hk w).2.1 he, Units.val_one, mul_one]
      ext i j
      exact (hColumn w j (fun hj => he ⟨j, hj⟩) i).symm
  have hRestore (g : C.H) :
      C.frameGram (g * k₀) = C.adjoint.units k₀ * C.frameGram g * k₀ := by
    simp only [frameGram, C.adjoint.units_mul, mul_assoc]
  have hx : x * k₀ = h := by simp [x]
  refine ⟨l * k₀, (C.ambientStandardLevi P).mul_mem hl hk₀, ?_⟩
  rw [hRestore l, hlGram, ← hRestore x, hx]

end Langlands.BaseChange.Unitary.SimilitudeModel
