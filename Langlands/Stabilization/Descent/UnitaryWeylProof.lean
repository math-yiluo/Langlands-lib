import Langlands.Stabilization.Descent.UnitaryFrame
import Langlands.Stabilization.Descent.UnitaryCentralizer
import Langlands.Stabilization.TwistedElliptic.MWNeutral

/-! # Normalizers and the positive chamber at the transported unitary identity -/

noncomputable section
open Matrix hiding J
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Descent
open TwistedElliptic UnitaryOrbit

namespace UnitaryOrbit.Diagonal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Chart} (F : Diagonal C)

private theorem det_m (n : Geom C.L.group) : (C.m n).det = 1 := C.det _

private theorem inj_m : Function.Injective C.m :=
  C.injective.comp (geomIso C.D.groupIso).symm.injective

private theorem lift_m (M : Mat) (hM : M.det = 1) : ∃ n, C.m n = M := by
  obtain ⟨y,hy⟩ := C.onto M hM
  exact ⟨geomIso C.D.groupIso y, by simp [Chart.m,hy]⟩

private def signAut (r s : Bool) : MulAut F.A.T.Target :=
  F.ab.trans (MulEquiv.trans
    (show MulAut (Kˣ × Kˣ) from {
      toFun := signs r s
      invFun := signs r s
      left_inv := by intro z; cases r <;> cases s <;> simp [signs]
      right_inv := by intro z; cases r <;> cases s <;> simp [signs]
      map_mul' := by intro ⟨a,b⟩ ⟨c,d⟩; cases r <;> cases s <;> simp [signs,mul_comm] }) F.ab.symm)

private def exchange : MulAut F.A.T.Target :=
  F.ab.trans (MulEquiv.prodComm.trans F.ab.symm)

private theorem sign_apply (r s : Bool) (y : F.A.T.Target) :
    F.ab (F.signAut r s y) = signs r s (F.ab y) := by
  apply MulEquiv.apply_symm_apply

private theorem exchange_apply (y : F.A.T.Target) :
    F.ab (F.exchange y) = (F.ab y).swap := by
  apply MulEquiv.apply_symm_apply

private theorem sign_sq (r s : Bool) : F.signAut r s * F.signAut r s = 1 := by
  apply MulEquiv.ext
  intro y
  apply F.ab.injective
  change F.ab (F.signAut r s (F.signAut r s y)) = F.ab y
  rw [sign_apply, sign_apply]
  cases r <;> cases s <;> simp [signs]

private theorem sign_mu (r s : Bool) : F.signAut r s F.mu = F.mu := by
  apply F.ab.injective
  rw [sign_apply, mu, F.ab.apply_symm_apply]
  cases r <;> cases s <;> simp [signs]

private theorem exchange_mu : F.exchange F.mu ≠ F.mu := by
  intro h
  have e := congrArg F.ab h
  rw [exchange_apply, mu, F.ab.apply_symm_apply] at e
  have e' := congrArg (fun z : Kˣ × Kˣ => (z.1 : K)) e
  norm_num at e'

private def entries (a : F.A.T.Points) (i : Fin 4) := C.m (F.A.T.incl a) i i

private theorem diagonal_entries (a : F.A.T.Points) :
    C.m (F.A.T.incl a) = diagonal (F.entries a) := by
  ext i j
  by_cases h : i = j
  · subst j; rw [diagonal_apply_eq]; rfl
  · rw [diagonal_apply_ne _ h]
    exact (F.torus _).mp ⟨a,rfl⟩ i j h

private theorem entries_prod (a : F.A.T.Points) :
    F.entries a 0 * (F.entries a 1 * (F.entries a 2 * F.entries a 3)) = 1 := by
  have h := det_m (F.A.T.incl a)
  rw [diagonal_entries, det_diagonal] at h
  simpa [Fin.prod_univ_succ] using h

private theorem coordinates (a : F.A.T.Points) :
    ((F.ab (F.A.T.conorm a)).1 : K) = F.entries a 0 * F.entries a 1 ∧
    ((F.ab (F.A.T.conorm a)).2 : K) = F.entries a 0 * F.entries a 2 := F.products a

private theorem twist_entries (a : F.A.T.Points) (i : Fin 4) :
    F.entries (F.A.T.twist a) i * F.entries a i.rev = 1 := by
  have h : C.m (geomAut C.L.twist (F.A.T.incl a)) * J * (C.m (F.A.T.incl a))ᵀ = J :=
    C.pinned _
  rw [← F.A.geometric.2.2.1, diagonal_entries, diagonal_entries, diagonal_transpose] at h
  have he := congrFun (congrFun h i) i.rev
  rw [mul_diagonal, diagonal_mul] at he
  fin_cases i <;> norm_num [J,d,S,diagonal_mul,Fin.rev] at he ⊢ <;> exact he

private theorem moves_perm (n : Geom C.L.group) (w : MulAut F.A.T.Target)
    (p : Fin 4 → Fin 4) (hr : ∀ i, p i.rev = (p i).rev)
    (hn : ∀ v : Fin 4 → K, C.m n * diagonal v = diagonal (v ∘ p) * C.m n)
    (hw : ∀ a b : F.A.T.Points, F.entries b = F.entries a ∘ p →
      w (F.A.T.conorm a) = F.A.T.conorm b) : F.A.T.Moves F.A.T n w := by
  intro a
  have e (a : F.A.T.Points) : C.m (n * F.A.T.incl a * n⁻¹) = diagonal (F.entries a ∘ p) := by
    rw [map_mul, map_mul, diagonal_entries, hn, mul_assoc, ← map_mul, mul_inv_cancel, map_one,
      mul_one]
  have h : n * F.A.T.incl a * n⁻¹ ∈ F.A.T.incl.range :=
    (F.torus _).mpr fun i j hij => by rw [e,diagonal_apply_ne _ hij]
  obtain ⟨b,hb⟩ := h
  have he : F.entries b = F.entries a ∘ p := by
    funext i
    unfold entries
    rw [hb,e,diagonal_apply_eq]
    rfl
  refine ⟨b,hb.symm,?_,hw _ _ he⟩
  apply inj_m
  rw [e,diagonal_entries]
  congr 1
  funext i
  have h₁ := F.twist_entries a (p i)
  have h₂ := F.twist_entries b i
  rw [he, Function.comp_apply,hr] at h₂
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h₁) (h₁.trans h₂.symm)

private theorem carries_perm (n : Geom C.L.group) (w : MulAut F.A.T.Target)
    (p : Fin 4 → Fin 4) (hp : ∀ i, p (p i) = i) (hr : ∀ i, p i.rev = (p i).rev)
    (hn : ∀ i j, j ≠ p i → C.m n i j = 0)
    (hw : ∀ a b : F.A.T.Points, F.entries b = F.entries a ∘ p →
      w (F.A.T.conorm a) = F.A.T.conorm b) : F.A.T.Carries F.A.T n w := by
  have h (v : Fin 4 → K) : C.m n * diagonal v = diagonal (v ∘ p) * C.m n := by
    ext i j
    rw [mul_diagonal,diagonal_mul,Function.comp_apply]
    by_cases hij : j = p i
    · rw [hij,mul_comm]
    · rw [hn _ _ hij,zero_mul,mul_zero]
  refine ⟨F.moves_perm n w p hr h hw, F.moves_perm n⁻¹ w.symm p hr ?_ ?_⟩
  · intro v
    have he := h (v ∘ p)
    rw [show (v ∘ p) ∘ p = v by funext i; simp [hp]] at he
    calc
      _ = C.m n⁻¹ * (diagonal v * C.m n) * C.m n⁻¹ := by
        rw [mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = _ := by rw [← he, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  · intro a b he
    apply w.symm_apply_eq.mpr
    exact (hw b a (by funext i; simp [he,hp])).symm

/-- Any monomial representative interchanging the middle two basis lines
and fixing the other two carries the interchange of product coordinates. -/
theorem carries_exchange (n : Geom C.L.group) (w : MulAut F.A.T.Target)
    (hn : ∀ i j, j ≠ (![0,2,1,3] : Fin 4 → Fin 4) i → C.m n i j = 0)
    (hw : ∀ y, F.ab (w y) = (F.ab y).swap) : F.A.T.Carries F.A.T n w := by
  apply F.carries_perm n w ![0,2,1,3] (by decide) (by decide) hn
  intro a b he
  apply F.ab.injective
  rw [hw]
  apply Prod.ext <;> apply Units.ext
  · rw [Prod.fst_swap, (F.coordinates a).2, (F.coordinates b).1, he]; rfl
  · rw [Prod.snd_swap, (F.coordinates a).1, (F.coordinates b).2, he]; rfl

private def perm : Bool → Bool → Fin 4 → Fin 4
  | false, false => ![0,1,2,3]
  | false, true => ![1,0,3,2]
  | true, false => ![2,3,0,1]
  | true, true => ![3,2,1,0]

private theorem carries_sign (n : Geom C.L.group) (r s : Bool)
    (hn : ∀ i j, j ≠ perm r s i → C.m n i j = 0) :
    F.A.T.Carries F.A.T n (F.signAut r s) := by
  apply F.carries_perm n _ (perm r s) (by cases r <;> cases s <;> decide)
    (by cases r <;> cases s <;> decide) hn
  intro a b he
  apply F.ab.injective
  rw [sign_apply]
  have hd := F.entries_prod a
  apply Prod.ext <;> apply Units.ext <;>
    cases r <;> cases s <;>
    simp [signs, (F.coordinates a).1, (F.coordinates a).2, (F.coordinates b).1,
      (F.coordinates b).2, he, perm, Units.val_inv_eq_inv_val] <;>
    first | ac_rfl | (rw [← _root_.mul_inv_rev]; apply inv_eq_of_mul_eq_one_right; rw [← hd]; ac_rfl)

private def rep (r s : Bool) : Mat := Matrix.of fun i j => if j = perm r s i then 1 else 0

private theorem rep_mul (r s : Bool) (M : Mat) (i j : Fin 4) :
    (rep r s * M) i j = M (perm r s i) j := by
  simp [rep,mul_apply]

private theorem rep_symm (r s : Bool) : (rep r s)ᵀ = rep r s := by
  ext i j
  have h : i = perm r s j ↔ j = perm r s i := by
    have e : ∀ r s i j, i = perm r s j ↔ j = perm r s i := by decide
    exact e r s i j
  simp [rep,h]

private theorem mul_rep (r s : Bool) (M : Mat) (i j : Fin 4) :
    (M * rep r s) i j = M i (perm r s j) := by
  change ((M * rep r s)ᵀ) j i = _
  rw [transpose_mul,rep_symm,rep_mul,transpose_apply]

private theorem rep_det (r s : Bool) : (rep r s).det = 1 := by
  cases r <;> cases s <;>
    simp [det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove,
      rep, perm]
  norm_num

private theorem sign_lift (r s : Bool) : ∃ n, C.m n = rep r s ∧
    F.A.T.Carries F.A.T n (F.signAut r s) := by
  obtain ⟨n,hn⟩ := lift_m (C := C) _ (rep_det r s)
  exact ⟨n,hn,F.carries_sign n r s (by intro i j h; simp [hn,rep,h])⟩

private def oddRep : Mat := !![-1,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,1]

private theorem exchange_lift : ∃ n, C.m n = oddRep ∧ F.A.T.Carries F.A.T n F.exchange := by
  have h : oddRep.det = 1 := by
    simp [oddRep, det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  obtain ⟨n,hn⟩ := lift_m (C := C) _ h
  refine ⟨n,hn,F.carries_exchange _ _ ?_ F.exchange_apply⟩
  intro i j hne
  rw [hn]
  fin_cases i <;> fin_cases j <;> simp [oddRep] at *

/-! ## Reduction using a point of the conorm kernel -/

private def productAt (z : Kˣ × Kˣ) (i : Fin 4) := if i = 1 then z.1 else z.2

private theorem middle_prod (a : F.A.T.Points) {i : Fin 4} (hi : i = 1 ∨ i = 2) :
    (productAt (F.ab (F.A.T.conorm a)) i : K) = F.entries a 0 * F.entries a i := by
  rcases hi with rfl|rfl
  · exact (F.coordinates a).1
  · exact (F.coordinates a).2

private theorem read_product {n : Geom C.L.group} {w : MulAut F.A.T.Target}
    (hn : F.A.T.Carries F.A.T n w) (h0 : C.m n 0 0 ≠ 0)
    {i : Fin 4} (hi : i = 1 ∨ i = 2) (j : Fin 4) (hj : C.m n i j ≠ 0) (a : F.A.T.Points) :
    (productAt (F.ab (w (F.A.T.conorm a))) i : K) = F.entries a 0 * F.entries a j := by
  obtain ⟨b,hb,_,hw⟩ := hn.1 a
  have hm := congrArg C.m (mul_inv_eq_iff_eq_mul.mp hb)
  rw [map_mul, map_mul, diagonal_entries, diagonal_entries] at hm
  have he (i j : Fin 4) (hij : C.m n i j ≠ 0) : F.entries b i = F.entries a j := by
    have e := congrFun (congrFun hm i) j
    rw [mul_diagonal,diagonal_mul,mul_comm] at e
    exact mul_right_cancel₀ hij e.symm
  rw [hw, middle_prod _ _ hi, he _ _ h0, he _ _ hj]

private theorem kernel_test : ∃ a : F.A.T.Points,
    F.A.T.conorm a = 1 ∧ F.entries a 0 = 2 ∧ F.entries a 3 = 2 := by
  let v : Fin 4 → K := ![2,1/2,1/2,2]
  have h : (diagonal v).det = 1 := by norm_num [det_diagonal, Fin.prod_univ_succ, v]
  obtain ⟨t,ht⟩ := lift_m (C := C) _ h
  obtain ⟨a,ha⟩ := (F.torus t).mpr fun i j hij => by rw [ht,diagonal_apply_ne _ hij]
  have he : F.entries a = v := by
    funext i; unfold entries; rw [ha,ht,diagonal_apply_eq]
  refine ⟨a,?_,by rw [he]; rfl,by rw [he]; rfl⟩
  apply F.ab.injective
  rw [map_one]
  apply Prod.ext <;> apply Units.ext <;>
    norm_num [(F.coordinates a).1,(F.coordinates a).2,he,v]

private theorem middle_cases {n : Geom C.L.group} {w : MulAut F.A.T.Target}
    (hn : F.A.T.Carries F.A.T n w) (h0 : C.m n 0 0 ≠ 0)
    (i : Fin 4) (hi : i = 1 ∨ i = 2) :
    (∀ y, productAt (F.ab (w y)) i = (F.ab y).1) ∨
    (∀ y, productAt (F.ab (w y)) i = (F.ab y).2) := by
  obtain ⟨j,hj⟩ : ∃ j, C.m n i j ≠ 0 := by
    by_contra! h
    exact one_ne_zero ((det_m n).symm.trans (det_eq_zero_of_row_eq_zero i h))
  have he := F.read_product hn h0 hi j hj
  have hm : j = 1 ∨ j = 2 := by
    obtain ⟨a,ha,h₁,h₄⟩ := F.kernel_test
    have e := he a
    rw [ha,map_one,map_one,h₁] at e
    have h : productAt 1 i = 1 := by simp [productAt]
    rw [h, Units.val_one] at e
    fin_cases j
    · norm_num [h₁] at e
    · exact .inl rfl
    · exact .inr rfl
    · norm_num [h₄] at e
  have eq (y) : productAt (F.ab (w y)) i = productAt (F.ab y) j := by
    obtain ⟨a,rfl⟩ := F.A.geometric.2.2.2.2.1 y
    exact Units.ext ((he a).trans (F.middle_prod a hm).symm)
  rcases hm with rfl|rfl
  · exact Or.inl eq
  · exact Or.inr eq

private theorem normalized {n : Geom C.L.group} {w : MulAut F.A.T.Target}
    (hn : F.A.T.Carries F.A.T n w) (h0 : C.m n 0 0 ≠ 0) : w = 1 ∨ w = F.exchange := by
  have h₁ : (∀ y, (F.ab (w y)).1 = (F.ab y).1) ∨ (∀ y, (F.ab (w y)).1 = (F.ab y).2) :=
    F.middle_cases hn h0 1 (.inl rfl)
  have h₂ : (∀ y, (F.ab (w y)).2 = (F.ab y).1) ∨ (∀ y, (F.ab (w y)).2 = (F.ab y).2) :=
    F.middle_cases hn h0 2 (.inr rfl)
  have ne : (F.ab (w (w.symm F.mu))).1 ≠ (F.ab (w (w.symm F.mu))).2 := by
    rw [w.apply_symm_apply, mu, F.ab.apply_symm_apply]
    intro h
    have e := congrArg (fun u : Kˣ => (u : K)) h
    norm_num at e
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact (ne ((h₁ _).trans (h₂ _).symm)).elim
  · exact Or.inl (MulEquiv.ext fun y => F.ab.injective (Prod.ext (h₁ y) (h₂ y)))
  · right
    apply MulEquiv.ext
    intro y
    apply F.ab.injective
    rw [exchange_apply]
    exact Prod.ext (h₁ y) (h₂ y)
  · exact (ne ((h₁ _).trans (h₂ _).symm)).elim

private theorem decompose {w : MulAut F.A.T.Target} (hw : w ∈ F.A.T.weyl) :
    ∃ r s, w = F.signAut r s ∨ w = F.signAut r s * F.exchange := by
  obtain ⟨n,hn⟩ := hw
  obtain ⟨i,hi⟩ : ∃ i, C.m n i 0 ≠ 0 := by
    by_contra! h
    exact one_ne_zero ((det_m n).symm.trans (det_eq_zero_of_column_eq_zero 0 h))
  have h : ∀ i, ∃ r s, perm r s 0 = i := by decide
  obtain ⟨r,s,e⟩ := h i
  obtain ⟨m,hm,hc⟩ := F.sign_lift r s
  have norm : F.signAut r s * w = 1 ∨ F.signAut r s * w = F.exchange :=
    F.normalized (n := m * n) (hn.trans hc) (by rw [map_mul,hm,rep_mul,e]; exact hi)
  have eq : w = F.signAut r s * (F.signAut r s * w) := by
    rw [← mul_assoc, sign_sq, one_mul]
  exact ⟨r,s,norm.imp (fun h => by rwa [h,mul_one] at eq) (fun h => by rwa [h] at eq)⟩

private theorem same_action {w : MulAut F.A.T.Target} {n m : Geom C.L.group}
    (hn : F.A.T.Carries F.A.T n w) (hm : F.A.T.Carries F.A.T m w) :
    ∃ t : F.A.T.Points, n = F.A.T.incl t * m := by
  have h : F.A.T.Carries F.A.T (n * m⁻¹) (.refl _) := by
    simpa using hm.symm.trans hn
  obtain ⟨t,ht⟩ := (F.A.faithful.2 _).mp h
  exact ⟨t, mul_inv_eq_iff_eq_mul.mp ht.symm⟩

private theorem odd_obstruction (v : Fin 4 → K) (hv : v 0 * (v 1 * (v 2 * v 3)) = 1) :
    ¬ specialOrthogonal S (diagonal v * oddRep) := by
  rintro ⟨_,h⟩
  have h₁ := congrFun (congrFun h 0) 3
  have h₂ := congrFun (congrFun h 1) 2
  simp [oddRep,S,mul_apply,Fin.sum_univ_succ] at h₁ h₂
  have e : v 0 * v 3 * (v 1 * v 2) = 1 := by rw [← hv]; ac_rfl
  rw [h₂,mul_one] at e
  rw [e] at h₁
  norm_num at h₁

private theorem sign_mem (r s : Bool) : F.signAut r s ∈ F.A.T.weyl := by
  obtain ⟨n,_,hn⟩ := F.sign_lift r s
  exact ⟨n,hn⟩

private theorem odd_mem (r s : Bool) : F.signAut r s * F.exchange ∈ F.A.T.weyl := by
  obtain ⟨n,_,hn⟩ := F.exchange_lift
  exact F.A.T.weyl.mul_mem (F.sign_mem r s) ⟨n,hn⟩

private theorem odd_ne (r s : Bool) : (F.signAut r s * F.exchange) F.mu ≠ F.mu := by
  intro h
  exact F.exchange_mu ((F.signAut r s).injective (h.trans (F.sign_mu r s).symm))

private theorem ambient_iff (w : MulAut F.A.T.Target) : w ∈ F.A.T.weyl ↔ ∃ r s : Bool,
    (∀ y, F.ab (w y) = signs r s (F.ab y)) ∨
    (∀ y, F.ab (w y) = signs r s (F.ab y).swap) := by
  have h (r s : Bool) (y : F.A.T.Target) :
      F.ab ((F.signAut r s * F.exchange) y) = signs r s (F.ab y).swap := by
    rw [MulAut.mul_apply, sign_apply, exchange_apply]
  constructor
  · intro hw
    obtain ⟨r,s,rfl|rfl⟩ := F.decompose hw
    · exact ⟨r,s,.inl (F.sign_apply r s)⟩
    · exact ⟨r,s,.inr (h r s)⟩
  · rintro ⟨r,s,e|e⟩
    · have he : w = F.signAut r s :=
        MulEquiv.ext fun y => F.ab.injective ((e y).trans (F.sign_apply r s y).symm)
      exact he.symm ▸ F.sign_mem r s
    · have he : w = F.signAut r s * F.exchange :=
        MulEquiv.ext fun y => F.ab.injective ((e y).trans (h r s y).symm)
      exact he.symm ▸ F.odd_mem r s

/-! ## Detecting the needed neutral elements by taking powers -/

open GroupScheme GroupScheme.IdentityComponent

private theorem component_power (q : Geom C.L.group) :
    ∃ e : ℕ, 0 < e ∧ ∀ y, q * geomAut C.L.twist y = y * q →
      y ^ e ∈ C.L.connectedPoints q := by
  let Z := MW.Neutral.C C.L q
  let E := geomEquiv C.L.group
  let e := Nat.card (RationalComponentQuotient Z.group)
  refine ⟨e,Nat.card_pos,?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := E.surjective y
  obtain ⟨t,ht⟩ := (MW.Neutral.full_iff C.L q z).mpr hy
  have hpow : (t ^ e) ∈ rationalIdentitySubgroup Z.group := by
    rw [← ker_rationalComponentProjection, MonoidHom.mem_ker, map_pow]
    exact pow_card_eq_one'
  obtain ⟨u,hu⟩ := hpow
  have hz : rationalPoints.map Z.hom t = z := ht
  have he : rationalPoints.map (identityComponentι Z.group) u = t ^ e := hu
  refine ⟨z ^ e,⟨u,?_⟩,map_pow E z e⟩
  change rationalPoints.map Z.hom (rationalPoints.map (identityComponentι Z.group) u) = _
  rw [he,map_pow,hz]

private theorem j_square : J * -J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J,d,S,mul_apply,Fin.sum_univ_succ,one_apply]

private theorem gram (a : K) (ha : a ≠ 0) (h4 : a ^ 4 = -1) : g a * (a • P) * (g a)ᵀ = S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, P, S, mul_apply, Fin.sum_univ_succ, diagonal_apply, vecMul, dotProduct] <;>
    field_simp <;> ring_nf <;> norm_num [show a ^ 5 = -a by rw [pow_succ,h4,neg_one_mul],h4]

private theorem transported {x : Geom C.L.group} (hx : C.m x = g C.a) : C.m (C.q x) * J = S := by
  have hp : C.m (geomAut C.L.twist x) * J * (C.m x)ᵀ = J := C.pinned _
  have he : C.m (geomAut C.L.twist x)⁻¹ * J = J * (C.m x)ᵀ := by
    calc
      _ = C.m (geomAut C.L.twist x)⁻¹ * (C.m (geomAut C.L.twist x) * J * (C.m x)ᵀ) := by rw [hp]
      _ = _ := by rw [← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  have hm : C.m C.D.origin = R C.a := C.origin
  have hq : C.q x = x * C.D.origin * (geomAut C.L.twist x)⁻¹ := by
    change x⁻¹⁻¹ * (geomIso C.D.groupIso (geometricPoint 1) * C.D.origin) *
      geomAut C.L.twist x⁻¹ = _
    simp [TwistedElliptic.geometricPoint]
  have ha : C.a ≠ 0 := by
    intro h
    have h' := C.fourth
    simp [h] at h'
  rw [hq,map_mul,map_mul,hm,mul_assoc,he,hx,← mul_assoc, mul_assoc (g C.a) (R C.a) J,
    R, Matrix.inv_eq_right_inv j_square, mul_assoc (C.a • P),neg_mul,← mul_neg,j_square,
    mul_one,gram _ ha C.fourth]

variable {q : Geom C.L.group} (hq : C.m q * J = S)
include hq

private theorem full_equation (n : Geom C.L.group) :
    q * geomAut C.L.twist n = n * q ↔ specialOrthogonal S (C.m n) := by
  have hp : C.m (geomAut C.L.twist n) * J * (C.m n)ᵀ = J := C.pinned _
  have h : Function.Injective (fun A : Mat => A * J * (C.m n)ᵀ) := by
    intro A B e
    have e' := congrArg (fun X : Mat => X * (C.m n⁻¹)ᵀ * -J) e
    simpa only [mul_assoc, ← transpose_mul, ← map_mul,inv_mul_cancel,map_one, transpose_one,
      one_mul, j_square, mul_one] using e'
  rw [← (inj_m (C := C)).eq_iff, ← h.eq_iff]
  simp only [map_mul, specialOrthogonal,det_m,true_and]
  rw [mul_assoc (C.m q),mul_assoc (C.m q),hp,
    mul_assoc (C.m n) (C.m q), hq, eq_comm]

private theorem neutral_root (X : K → Mat) (h₀ : X 0 = 1)
    (ha : ∀ t u, X (t + u) = X t * X u) (hs : ∀ t, specialOrthogonal S (X t)) (a : K) :
    ∃ n ∈ C.L.connectedPoints q, C.m n = X a := by
  obtain ⟨e,he,h⟩ := component_power q
  obtain ⟨y,hy⟩ := lift_m (C := C) _ (hs (a / e)).1
  have hpow (k : ℕ) : C.m (y ^ k) = X (k * (a / e)) := by
    induction k with
    | zero => simp [h₀]
    | succ k ih => rw [pow_succ,map_mul,ih,hy,← ha,Nat.cast_succ,add_mul,one_mul]
  refine ⟨y ^ e,h y ((full_equation hq y).mpr (by rw [hy]; exact hs _)), ?_⟩
  rw [hpow, mul_div_cancel₀ _ (by exact_mod_cast he.ne')]

private def root : Bool → K → Mat
  | false, t => !![1,t,0,0; 0,1,0,0; 0,0,1,-t; 0,0,0,1]
  | true, t => !![1,0,t,0; 0,1,0,-t; 0,0,1,0; 0,0,0,1]

omit hq in
private theorem root_zero (b : Bool) : root b 0 = 1 := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;> simp [root,one_apply]

omit hq in
private theorem root_add (b : Bool) (t u : K) : root b (t+u) = root b t * root b u := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [root,mul_apply,Fin.sum_univ_succ,add_comm]

omit hq in
private theorem root_SO (b : Bool) (t : K) : specialOrthogonal S (root b t) := by
  constructor
  · have ht : (root b t).IsUpperTriangular := by
      intro i j h
      cases b <;> fin_cases i <;> fin_cases j <;> simp [root] at *
    rw [det_of_isUpperTriangular ht]
    cases b <;> simp [root,Fin.prod_univ_succ]
  · ext i j
    cases b <;> fin_cases i <;> fin_cases j <;> simp [root,S,mul_apply,Fin.sum_univ_succ]

private theorem neutral_up (b : Bool) (a : K) :
    ∃ n ∈ C.L.connectedPoints q, C.m n = root b a :=
  neutral_root hq _ (root_zero b) (root_add b) (root_SO b) a

private theorem neutral_down (b : Bool) (a : K) :
    ∃ n ∈ C.L.connectedPoints q, C.m n = (root b a)ᵀ := by
  refine neutral_root hq (fun t => (root b t)ᵀ) ?_ ?_ ?_ a
  · rw [root_zero,transpose_one]
  · intro t u
    rw [add_comm t u,root_add,transpose_mul]
  · intro t
    refine ⟨(det_transpose _).trans (root_SO b t).1,?_⟩
    ext i j
    cases b <;> fin_cases i <;> fin_cases j <;> simp [root,S,mul_apply,Fin.sum_univ_succ]

/-! ## The Weyl group of the neutral centralizer -/

private theorem simple_local (b : Bool) : F.signAut b (!b) ∈ F.A.localWeyl q := by
  obtain ⟨u,hu,eu⟩ := neutral_up hq b 1
  obtain ⟨l,hl,el⟩ := neutral_down hq b (-1)
  refine ⟨u*l*u, (C.L.connectedPoints q).mul_mem ((C.L.connectedPoints q).mul_mem hu hl) hu,
    F.carries_sign _ _ _ ?_⟩
  intro i j hij
  rw [map_mul,map_mul,eu,el]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [mul_apply,Fin.sum_univ_succ,transpose_apply] <;> simp [root,perm] at hij ⊢

private theorem sign_local (r s : Bool) : F.signAut r s ∈ F.A.localWeyl q := by
  cases r <;> cases s
  · have he : F.signAut false false = 1 :=
      MulEquiv.ext fun y => F.ab.injective (F.sign_apply false false y)
    rw [he]
    exact (F.A.localWeyl q).one_mem
  · exact F.simple_local hq false
  · exact F.simple_local hq true
  · have he : F.signAut true true = F.signAut true false * F.signAut false true := by
      apply MulEquiv.ext
      intro y
      apply F.ab.injective
      rw [MulAut.mul_apply, sign_apply, sign_apply, sign_apply]
      rfl
    rw [he]
    exact (F.A.localWeyl q).mul_mem (F.simple_local hq true) (F.simple_local hq false)

private theorem exchange_not_local : F.exchange ∉ F.A.localWeyl q := by
  rintro ⟨n,hn,hw⟩
  obtain ⟨m,hm,hc⟩ := F.exchange_lift
  obtain ⟨t,ht⟩ := F.same_action hw hc
  have h := (full_equation hq n).mp (MW.Neutral.commutes hn)
  rw [ht,map_mul,hm,diagonal_entries] at h
  exact odd_obstruction _ (F.entries_prod t) h

private theorem local_decompose {w : MulAut F.A.T.Target} (hw : w ∈ F.A.localWeyl q) :
    ∃ r s, w = F.signAut r s := by
  obtain ⟨r,s,e|e⟩ := F.decompose (F.A.localWeyl_le _ hw)
  · exact ⟨r,s,e⟩
  · have h := (F.A.localWeyl q).mul_mem (F.sign_local hq r s) hw
    rw [e, ← mul_assoc, sign_sq, one_mul] at h
    exact (F.exchange_not_local hq h).elim

private theorem local_iff (w : MulAut F.A.T.Target) : w ∈ F.A.localWeyl q ↔
    ∃ r s : Bool, ∀ y, F.ab (w y) = signs r s (F.ab y) := by
  constructor
  · intro hw
    obtain ⟨r,s,rfl⟩ := F.local_decompose hq hw
    exact ⟨r,s,F.sign_apply r s⟩
  · rintro ⟨r,s,h⟩
    have he : w = F.signAut r s :=
      MulEquiv.ext fun y => F.ab.injective ((h y).trans (F.sign_apply r s y).symm)
    exact he.symm ▸ F.sign_local hq r s

private theorem stabilizer (w : MulAut F.A.T.Target) (hw : w ∈ F.A.T.weyl) :
    w F.mu = F.mu ↔ w ∈ F.A.localWeyl q := by
  constructor
  · intro h
    obtain ⟨r,s,rfl|rfl⟩ := F.decompose hw
    · exact F.sign_local hq r s
    · exact (F.odd_ne r s h).elim
  · intro h
    obtain ⟨r,s,rfl⟩ := F.local_decompose hq h
    exact F.sign_mu r s

omit hq in
private theorem sign_injective {r s t u : Bool} (e : F.signAut r s = F.signAut t u) :
    (r,s) = (t,u) := by
  let a : Kˣ := Units.mk0 2 (by norm_num)
  have h := congrArg (fun w : MulAut F.A.T.Target => F.ab (w (F.ab.symm (a,a)))) e
  change F.ab (F.signAut _ _ _) = F.ab (F.signAut _ _ _) at h
  rw [sign_apply,sign_apply,F.ab.apply_symm_apply] at h
  have hi (i j : Bool) (he : (if i then a⁻¹ else a) = (if j then a⁻¹ else a)) : i = j := by
    have he' := congrArg (fun z : Kˣ => (z : K)) he
    cases i <;> cases j <;> first | rfl | norm_num [a,Units.val_inv_eq_inv_val] at he'
  exact Prod.ext (hi _ _ (congrArg Prod.fst h)) (hi _ _ (congrArg Prod.snd h))

private theorem local_card : Nat.card (F.A.localWeyl q) = 4 := by
  let f : Bool × Bool → F.A.localWeyl q := fun p => ⟨_, F.sign_local hq p.1 p.2⟩
  have h : Function.Bijective f := by
    constructor
    · intro a b he
      exact F.sign_injective (congrArg Subtype.val he)
    · rintro ⟨w,hw⟩
      obtain ⟨r,s,rfl⟩ := F.local_decompose hq hw
      exact ⟨(r,s),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f h)]
  simp

omit hq in
private theorem ambient_card : Nat.card F.A.T.weyl = 8 := by
  let f : Bool × (Bool × Bool) → F.A.T.weyl := fun p =>
    if p.1 then ⟨_,F.odd_mem p.2.1 p.2.2⟩ else ⟨_,F.sign_mem p.2.1 p.2.2⟩
  have h : Function.Bijective f := by
    constructor
    · rintro ⟨b,r,s⟩ ⟨c,t,u⟩ he
      have e := congrArg Subtype.val he
      cases b <;> cases c
      · exact Prod.ext rfl (F.sign_injective e)
      · change F.signAut r s = F.signAut t u * F.exchange at e
        exact (F.odd_ne t u (by rw [← e,sign_mu])).elim
      · change F.signAut r s * F.exchange = F.signAut t u at e
        exact (F.odd_ne r s (by rw [e,sign_mu])).elim
      · change F.signAut r s * F.exchange = F.signAut t u * F.exchange at e
        exact Prod.ext rfl (F.sign_injective (mul_right_cancel e))
    · rintro ⟨w,hw⟩
      obtain ⟨r,s,rfl|rfl⟩ := F.decompose hw
      · exact ⟨(false,r,s),rfl⟩
      · exact ⟨(true,r,s),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f h)]
  simp

/-! ## The Borel of the orthogonal centralizer -/

omit hq in
/-- Interchanging the middle basis vectors preserves the upper triangular
subgroup in the orthogonal group of the antidiagonal form. -/
theorem upper_exchange_iff (X : Mat) (hx : specialOrthogonal S X) :
    let M : Mat := !![1,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,1]
    (∀ i j, j < i → (M * X * M) i j = 0) ↔ ∀ i j, j < i → X i j = 0 := by
  intro M
  have step (Y : Mat) (hy : specialOrthogonal S Y) (hu : ∀ i j, j < i → Y i j = 0) :
      ∀ i j, j < i → (M * Y * M) i j = 0 := by
    have ht : Y.IsUpperTriangular := fun {_ _} h => hu _ _ h
    have hn : Y 1 1 ≠ 0 := by
      intro h
      have hd := hy.1
      rw [det_of_isUpperTriangular ht] at hd
      simp [Fin.prod_univ_succ,h] at hd
    have h₁₂ : Y 1 2 = 0 := by
      have e := congrFun (congrFun hy.2 1) 1
      simp [S,mul_apply,Fin.sum_univ_succ,hu 1 0 (by decide)] at e
      have h : 2 * Y 1 1 * Y 1 2 = 0 := by linear_combination e
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hn)
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [M,mul_apply,vecMul,dotProduct,Fin.sum_univ_succ,h₁₂] at hij ⊢ <;> apply hu <;> decide
  refine ⟨fun h => ?_,step X hx⟩
  have hM : M * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M,mul_apply,Fin.sum_univ_succ,one_apply]
  have ht : Mᵀ = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hs : M * S * M = S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M,S,mul_apply,Fin.sum_univ_succ]
  have hm : specialOrthogonal S (M * X * M) := by
    constructor
    · rw [det_mul, det_mul, hx.1, mul_one, ← det_mul, hM, det_one]
    · rw [transpose_mul,transpose_mul,ht]
      calc
        _ = M * (X * (M * S * M) * Xᵀ) * M := by simp only [mul_assoc]
        _ = S := by rw [hs,hx.2,hs]
  have e := step _ hm h
  rwa [← mul_assoc,← mul_assoc,hM,one_mul,mul_assoc,hM,mul_one] at e

private def positiveTest : Mat := !![1,1,1,-1; 0,1,0,-1; 0,0,1,-1; 0,0,0,1]

omit hq in
private theorem positive_upper : ∀ i j, j < i → positiveTest i j = 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [positiveTest] at *

omit hq in
private theorem positive_rigid (Y : Mat) (hu : ∀ i j, j < i → Y i j = 0)
    (v : Fin 4 → K) (hv : ∀ i, v i ≠ 0) (r s : Bool)
    (he : Y * (diagonal v * rep r s) = diagonal v * rep r s * positiveTest) :
    r = false ∧ s = false := by
  have h : perm r s 0 = 0 := by
    by_contra hn
    let i := perm r s 0
    have hi : 0 < i := Fin.pos_iff_ne_zero.mpr hn
    have hp : perm r s i = 0 := by unfold i; cases r <;> cases s <;> rfl
    have e := congrFun (congrFun he i) i
    rw [← mul_assoc,mul_rep,mul_diagonal,hp,hu i 0 hi,zero_mul,mul_assoc,diagonal_mul,
      rep_mul,hp] at e
    have hne : positiveTest 0 i ≠ 0 := by generalize i = j; fin_cases j <;> simp [positiveTest]
    exact mul_ne_zero (hv i) hne e.symm
  cases r <;> cases s <;> simp [perm] at h ⊢

private theorem chamber_eq : F.chamber q = {1} := by
  ext w
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw,hμ,n,hn,hb⟩
    obtain ⟨r,s,rfl⟩ := F.local_decompose hq ((F.stabilizer hq w hw).mp hμ)
    obtain ⟨m,hm,hc⟩ := F.sign_lift r s
    obtain ⟨t,ht⟩ := F.same_action hn hc
    obtain ⟨a,ha,ea⟩ := neutral_up hq false 1
    obtain ⟨b,hb',eb⟩ := neutral_up hq true 1
    let u := a * b
    have huq : u ∈ C.L.connectedPoints q := (C.L.connectedPoints q).mul_mem ha hb'
    have hu : C.m u = positiveTest := by
      unfold u
      rw [map_mul,ea,eb]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [root,positiveTest,mul_apply,Fin.sum_univ_succ]
    have hub : u ∈ MW.borel F.A.P := (F.upper u).mpr (by rw [hu]; exact positive_upper)
    have hy := (hb.2 u huq).mpr hub
    rw [one_smul] at hy
    have e := congrArg C.m (show (n * u * n⁻¹) * n = n * u by group)
    rw [map_mul, map_mul C.m n u, hu, show C.m n = diagonal (F.entries t) * rep r s by
      rw [ht,map_mul,diagonal_entries,hm]] at e
    have hv (i) : F.entries t i ≠ 0 := by
      simpa using right_ne_zero_of_mul_eq_one (F.twist_entries t i.rev)
    obtain ⟨rfl,rfl⟩ := positive_rigid _ ((F.upper _).mp hy) _ hv r s e
    exact MulEquiv.ext fun y => F.ab.injective (F.sign_apply false false y)
  · rintro rfl
    refine ⟨F.A.T.weyl.one_mem,rfl,1,F.A.T.carries_one,?_,?_⟩
    · change (1 : Geom C.L.group)⁻¹⁻¹ * ((1 : Gal ℚ) • q) * geomAut C.L.twist 1⁻¹ = q
      simp
    · intro u _; simp

end UnitaryOrbit.Diagonal

theorem unitaryWeyl : UnitaryWeylStatement := by
  intro C F x hx
  have hq := Diagonal.transported hx
  exact ⟨F.ambient_iff,F.local_iff hq,F.stabilizer hq,F.ambient_card,F.local_card hq,
    F.chamber_eq hq⟩

end Langlands.Stabilization.Descent
