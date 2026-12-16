import Langlands.Endoscopy.Real.RealEllipticCohomologyStatement

/-! # Splitting classes in fixed points of elliptic real tori -/

noncomputable section

namespace Langlands.Endoscopy.Real

namespace EllipticSplitting

universe u v

/-- Use multiplicative notation for the character group. -/
abbrev Point (X : Type u) [CommGroup X] := X →* ℂˣ

variable {X : Type u} [CommGroup X] (θ : MulAut X)

def sigma : Point X →* Point X where
  toFun t := {
    toFun x := (star (t x))⁻¹
    map_one' := by simp
    map_mul' := by intros; simp [mul_comm] }
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp [mul_comm]

theorem sigma_apply (t : Point X) (x : X) : sigma t x = (star (t x))⁻¹ := rfl

theorem sigma_sigma (t : Point X) : sigma (sigma t) = t := by
  ext x : 1
  simp [sigma_apply]

/-- The fixed points for the action on the character group. -/
def fixed : Subgroup (Point X) where
  carrier := {t | ∀ x, t (θ x) = t x}
  one_mem' := fun _ => rfl
  mul_mem' := by intro a b ha hb x; exact congrArg₂ (· * ·) (ha x) (hb x)
  inv_mem' := by intro a ha x; exact congrArg Inv.inv (ha x)

/-- A cocycle is determined by its value at complex conjugation. -/
def cycles : Subgroup (Point X) := fixed θ ⊓ (MonoidHom.id _ * sigma).ker

theorem mem_cycles (t : Point X) : t ∈ cycles θ ↔ t ∈ fixed θ ∧ t * sigma t = 1 := Iff.rfl

def delta : Point X →* Point X := MonoidHom.id _ / sigma

theorem delta_apply (b : Point X) (x : X) : delta b x = b x * star (b x) :=
  div_inv_eq_mul _ _

theorem delta_mem {b : Point X} (h : b ∈ fixed θ) : delta b ∈ cycles θ := by
  rw [mem_cycles]
  constructor
  · intro x
    rw [delta_apply, delta_apply, h x]
  · ext x : 1
    rw [MonoidHom.mul_apply, sigma_apply, delta_apply, star_mul, star_star, mul_inv_cancel]
    rfl

def boundary : fixed θ →* cycles θ :=
  (delta.comp (fixed θ).subtype).codRestrict _ (fun b => delta_mem θ b.property)

abbrev H1 := cycles θ ⧸ (boundary θ).range

def classOf : cycles θ →* H1 θ := QuotientGroup.mk' _

theorem class_eq_one (t : cycles θ) : classOf θ t = 1 ↔ ∃ b ∈ fixed θ, delta b = t.val := by
  refine (QuotientGroup.eq_one_iff (N := (boundary θ).range) t).trans ?_
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b.val,b.property,congrArg Subtype.val h⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨⟨b,hb⟩,Subtype.ext h⟩

/-- Take the positive real part of the polar decomposition in each character. -/
def magnitude : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 (‖(z : ℂ)‖ : ℂ) (by exact_mod_cast norm_ne_zero_iff.mpr z.ne_zero)
  map_one' := Units.ext (by simp)
  map_mul' z w := Units.ext (by simp)

theorem magnitude_mul (z : ℂˣ) : magnitude z * star (magnitude z) = z * star z := by
  apply Units.ext
  simp only [Units.val_mul, Units.coe_star, Complex.star_def]
  change (‖(z : ℂ)‖ : ℂ) * (starRingEnd ℂ) (‖(z : ℂ)‖ : ℂ) = _
  rw [Complex.conj_ofReal, ← sq, Complex.mul_conj']

theorem magnitude_eq {z w : ℂˣ} (h : z * star z = w * star w) : magnitude z = magnitude w := by
  have he := congrArg (fun a : ℂˣ => ‖(a : ℂ)‖) h
  simp only [Units.val_mul, Units.coe_star, norm_mul, norm_star] at he
  have hn : ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := by nlinarith [norm_nonneg (z : ℂ),norm_nonneg (w : ℂ)]
  apply Units.ext
  exact congrArg Complex.ofReal hn

/-- An ordinary trivialization gives one in the fixed torus. -/
theorem descend (t : cycles θ) : classOf θ t = 1 ↔ ∃ b : Point X, delta b = t.val := by
  rw [class_eq_one]
  refine ⟨fun ⟨b,_,h⟩ => ⟨b,h⟩, ?_⟩
  rintro ⟨b,hb⟩
  refine ⟨magnitude.comp b, fun x => magnitude_eq ?_, ?_⟩
  · rw [← delta_apply, ← delta_apply, hb]
    exact t.property.1 x
  · rw [← hb]
    ext x : 1
    rw [delta_apply, delta_apply]
    exact magnitude_mul _

theorem class_eq (t u : cycles θ) : classOf θ t = classOf θ u ↔
    ∃ b : Point X, delta b = t.val / u.val := by
  rw [← div_eq_one, ← map_div, descend]
  rfl


variable {R : Type v} [Fintype R]

/-- Evaluation of a cocharacter on a complex unit. -/
def evaluate (l : X →* Multiplicative ℤ) : ℂˣ →* Point X where
  toFun a := {
    toFun x := a ^ (l x).toAdd
    map_one' := by simp
    map_mul' := by intros; simp [zpow_add] }
  map_one' := by ext x : 1; exact one_zpow _
  map_mul' := by intros; ext x : 1; exact mul_zpow _ _ _

/-- The product over the inversion set in the splitting cocycle. -/
def correction (l : R → X →* Multiplicative ℤ) : (R → ℂˣ) →* Point X where
  toFun a := ∏ i, evaluate (l i) (a i)
  map_one' := by simp
  map_mul' := by intros; simp [Finset.prod_mul_distrib]

theorem correction_apply (l : R → X →* Multiplicative ℤ) (a : R → ℂˣ) (x : X) :
    correction l a x = ∏ i, a i ^ (l i x).toAdd := by
  change (∏ i, evaluate (l i) (a i)) x = _
  rw [MonoidHom.finsetProd_apply]
  rfl

theorem correction_fixed (l : R → X →* Multiplicative ℤ) (a : R → ℂˣ) (p : Equiv.Perm R)
    (hl : ∀ i x, l i (θ x) = l (p i) x) (ha : ∀ i, a (p i) = a i) :
    correction l a ∈ fixed θ := by
  intro x
  rw [correction_apply, correction_apply, ← Equiv.prod_comp p (fun i => a i ^ (l i x).toAdd)]
  simp only [hl, ha]

theorem delta_evaluate (l : X →* Multiplicative ℤ) (a : ℂˣ) :
    delta (evaluate l a) = evaluate l (a * star a) := by
  ext x : 1
  rw [delta_apply]
  change a ^ (l x).toAdd * star (a ^ (l x).toAdd) = (a * star a) ^ (l x).toAdd
  rw [star_zpow, mul_zpow]

theorem rescale_unit {a b : ℂˣ} {r : ℝ} (hr : 0 < r) (h : (b : ℂ) = r * (a : ℂ)) :
    ∃ c : ℂˣ, b = c * star c * a := by
  let c := Units.mk0 (Real.sqrt r : ℂ) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne')
  refine ⟨c,Units.ext ?_⟩
  simp only [Units.val_mul, Units.coe_star, Complex.star_def, h]
  change (r : ℂ) * a.val = (Real.sqrt r : ℂ) * starRingEnd ℂ (Real.sqrt r : ℂ) * a.val
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]

/-- Positive rescaling changes the correction by an ordinary coboundary. -/
theorem rescale (l : R → X →* Multiplicative ℤ) {a b : R → ℂˣ}
    (h : ∀ i, ∃ r : ℝ, 0 < r ∧ (b i : ℂ) = r * (a i : ℂ)) :
    ∃ c : Point X, correction l b = delta c * correction l a := by
  have hs (i : R) : ∃ z : ℂˣ, b i = z * star z * a i := by
    obtain ⟨_,hr,he⟩ := h i
    exact rescale_unit hr he
  choose z hz using hs
  refine ⟨correction l z, ?_⟩
  change (∏ i, evaluate (l i) (b i)) = delta (∏ i, evaluate (l i) (z i)) *
    ∏ i, evaluate (l i) (a i)
  rw [map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [delta_evaluate, ← map_mul, hz]

variable {G : Type*} [Group G]

/-- The value at complex conjugation, transported back by `h`. -/
def transported (ι : Point X →* G) (S : MulAut G) (h n : G) (t : Point X) :=
  ι t * n * (S h)⁻¹ * h

theorem transported_mul (ι : Point X →* G) (S : MulAut G) (h n : G) (u t : Point X) :
    transported ι S h n (u * t) = ι u * transported ι S h n t := by
  simp only [transported, map_mul, mul_assoc]

/-- The ordinary splitting computation with rescaled data suffices for
triviality of the twisted class for the original data. -/
theorem splitting (ι : Point X →* G) (hi : Function.Injective ι) (S A : MulAut G)
    (h n : G) (he : ∀ t, A (ι t) = ι (t.comp θ.toMonoidHom)) (hc : Function.Commute A S)
    (hh : A h = h) (hn : A n = n)
    (l : R → X →* Multiplicative ℤ) (p : Equiv.Perm R) (hl : ∀ i x, l i (θ x) = l (p i) x)
    (a b : R → ℂˣ) (ha : ∀ i, a (p i) = a i)
    (hb : ∀ i, ∃ r : ℝ, 0 < r ∧ (b i : ℂ) = r * (a i : ℂ))
    (ho : ∃ d : Point X, transported ι S h n (correction l b) = ι (delta d)) :
    ∃ t : cycles θ, transported ι S h n (correction l a) = ι t.val ∧ classOf θ t = 1 := by
  obtain ⟨d,hd⟩ := ho
  obtain ⟨c,heq⟩ := rescale l hb
  rw [heq, transported_mul] at hd
  let t := delta (c⁻¹ * d)
  have ht : transported ι S h n (correction l a) = ι t := by
    have hcancel := (inv_mul_eq_iff_eq_mul.mpr hd.symm).symm
    unfold t
    rw [hcancel, map_mul delta, map_inv delta, map_mul ι, map_inv ι]
  have hf : t ∈ fixed θ := by
    have ht' : (correction l a).comp θ.toMonoidHom = correction l a :=
      MonoidHom.ext (correction_fixed θ l a p hl ha)
    have hA : A (ι t) = ι t := by
      rw [← ht, transported, map_mul, map_mul, map_mul, map_inv, he, ht', hc h, hn, hh]
    rw [he] at hA
    exact fun x => DFunLike.congr_fun (hi hA) x
  have hz : t ∈ cycles θ := by
    have hz' := delta_mem (1 : MulAut X) (b := c⁻¹ * d) (fun _ => rfl)
    exact ⟨hf,hz'.2⟩
  exact ⟨⟨t,hz⟩,ht,(descend θ _).mpr ⟨c⁻¹ * d,rfl⟩⟩

/-- A factor obtained by evaluation at this class is one, for any character. -/
theorem factor_one (ι : Point X →* G) (hi : Function.Injective ι) (S A : MulAut G)
    (h n : G) (he : ∀ t, A (ι t) = ι (t.comp θ.toMonoidHom)) (hc : Function.Commute A S)
    (hh : A h = h) (hn : A n = n)
    (l : R → X →* Multiplicative ℤ) (p : Equiv.Perm R) (hl : ∀ i x, l i (θ x) = l (p i) x)
    (a b : R → ℂˣ) (ha : ∀ i, a (p i) = a i)
    (hb : ∀ i, ∃ r : ℝ, 0 < r ∧ (b i : ℂ) = r * (a i : ℂ))
    (ho : ∃ d : Point X, transported ι S h n (correction l b) = ι (delta d))
    (t : cycles θ) (ht : transported ι S h n (correction l a) = ι t.val)
    (χ : H1 θ →* ℂˣ) : χ (classOf θ t) = 1 := by
  obtain ⟨u,hu,hu'⟩ := splitting θ ι hi S A h n he hc hh hn l p hl a b ha hb ho
  have htu : t = u := Subtype.ext (hi (ht.symm.trans hu))
  rw [htu,hu',map_one]

/-- Invariant signs on the character lattice. -/
def signs : Subgroup (X →* ℤˣ) where
  carrier := {s | ∀ x, s (θ x) = s x}
  one_mem' := fun _ => rfl
  mul_mem' := by intro a b ha hb x; exact congrArg₂ (· * ·) (ha x) (hb x)
  inv_mem' := by intro a ha x; exact congrArg Inv.inv (ha x)

def signCycle : signs θ →* cycles θ where
  toFun s := ⟨complexSign s.val,by
    rw [mem_cycles]
    constructor
    · intro x
      exact congrArg ((Units.map (Int.castRingHom ℂ).toMonoidHom)) (s.property x)
    · ext x : 1
      rw [MonoidHom.mul_apply, sigma_apply, MonoidHom.one_apply]
      have h : star (complexSign s.val x) = complexSign s.val x := by
        apply Units.ext
        rw [Units.coe_star]
        exact Complex.conj_ofReal _ |>.trans (by rfl)
      rw [h,mul_inv_cancel]⟩
  map_one' := Subtype.ext (MonoidHom.ext fun _ => map_one (Units.map (Int.castRingHom ℂ).toMonoidHom))
  map_mul' a b := Subtype.ext (MonoidHom.ext fun x =>
    map_mul (Units.map (Int.castRingHom ℂ).toMonoidHom) (a.val x) (b.val x))

end EllipticSplitting

universe u

open EllipticSplitting

/-- Sign coordinates for real cohomology of the fixed points of an elliptic torus. -/
def RealEllipticSplittingStatement : Prop :=
  ∀ (X : Type u) [CommGroup X] (θ : MulAut X), Function.Bijective ((classOf θ).comp (signCycle θ))

end Langlands.Endoscopy.Real
