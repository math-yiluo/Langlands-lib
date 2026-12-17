import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Flatness across a principal closed subscheme -/

open TensorProduct LinearMap Function
open TensorProduct.AlgebraTensorModule (distribBaseChange)

namespace Langlands.CommutativeAlgebra.BeauvilleLaszlo

variable {A R M N F : Type*} [CommRing A] [CommRing R] [Algebra A R]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup F] [Module A F] {t : A}

/-- Presentation of the residue ring by a single equation, in a form that
also allows a chosen identification with the residue ring of another algebra. -/
structure Residue (t : A) (R : Type*) [CommRing R] [Algebra A R] : Prop where
  surj : Surjective (algebraMap A R)
  ker : ∀ x : A, algebraMap A R x = 0 ↔ t ∣ x

namespace Residue

variable (h : Residue t R)
include h

lemma tensor_surj (M : Type*) [AddCommGroup M] [Module A M] (z : R ⊗[A] M) :
    ∃ m : M, 1 ⊗ₜ[A] m = z := by
  obtain ⟨x, rfl⟩ := LinearMap.rTensor_surjective M
    (show Surjective (Algebra.linearMap A R) from h.surj) z
  obtain ⟨m, rfl⟩ := (TensorProduct.lid A M).symm.surjective x
  exact ⟨m, by simp⟩

lemma tensor_zero (m : M) : (1 : R) ⊗ₜ[A] m = 0 ↔ ∃ x : M, t • x = m := by
  have ex : Exact (t • (LinearMap.id : A →ₗ[A] A)) (Algebra.linearMap A R) :=
    fun a => (h.ker a).trans (by simp [dvd_def, eq_comm])
  have eq := rTensor_exact M ex h.surj (1 ⊗ₜ[A] m)
  rw [rTensor_smul, rTensor_id, rTensor_tmul, Algebra.linearMap_apply, map_one] at eq
  rw [eq]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨TensorProduct.lid A M x, by simpa using congrArg (TensorProduct.lid A M) hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ[A] x, by simp⟩

private lemma kernel_injective (p : F →ₗ[A] N) (hn : IsSMulRegular N t) :
    Injective ((LinearMap.ker p).subtype.baseChange R) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨k, rfl⟩ := h.tensor_surj _ z
  rw [baseChange_tmul] at hz
  obtain ⟨y, hy⟩ := (h.tensor_zero _).mp hz
  have hy' : y ∈ LinearMap.ker p := hn.right_eq_zero_of_smul (by rw [← map_smul, hy]; exact k.2)
  exact (h.tensor_zero _).mpr ⟨⟨y, hy'⟩, Subtype.ext hy⟩

set_option maxHeartbeats 500000 in
private lemma kernel_tensor [Module.Flat R (R ⊗[A] M)] (p : F →ₗ[A] N)
    (hn : IsSMulRegular N t) (k : M ⊗[A] (LinearMap.ker p)) (x : M ⊗[A] F)
    (e : (LinearMap.ker p).subtype.lTensor M k = t • x) : ∃ l, t • l = k := by
  apply (h.tensor_zero k).mp
  apply (distribBaseChange A R M (LinearMap.ker p)).injective
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := R ⊗[A] M) _
    (h.kernel_injective p hn)
  rw [map_zero, map_zero]
  suffices ∀ z : M ⊗[A] (LinearMap.ker p),
      ((LinearMap.ker p).subtype.baseChange R).lTensor (R ⊗[A] M)
        (distribBaseChange A R M (LinearMap.ker p) (1 ⊗ₜ[A] z)) =
      distribBaseChange A R M F (1 ⊗ₜ[A] ((LinearMap.ker p).subtype.lTensor M z)) by
    rw [this, e, (h.tensor_zero _).mpr ⟨x, rfl⟩, map_zero]
  intro z
  induction z using TensorProduct.inductionOn
  · simp
  · rename_i a b ha hb
    simp only [tmul_add, map_add, ha, hb]

omit h in
private lemma tensor_presentation (M : Type*) [AddCommGroup M] [Module A M]
    (p : F →ₗ[A] N) (hp : Surjective p) :
    Exact ((LinearMap.ker p).subtype.lTensor M) (p.lTensor M) :=
  lTensor_exact M p.exact_subtype_ker_map hp

/-- Flatness modulo `t` suffices for tensoring with a `t`-regular module
to preserve `t`-regularity. -/
theorem regular_tensor [Module.Flat R (R ⊗[A] M)]
    (hm : IsSMulRegular M t) (hn : IsSMulRegular N t) : IsSMulRegular (M ⊗[A] N) t := by
  let p := Finsupp.linearCombination A (id : N → N)
  have hp : Surjective p := fun n => ⟨Finsupp.single n 1, by simp [p]⟩
  have ex := tensor_presentation M p hp
  have reg : IsSMulRegular (M ⊗[A] (N →₀ A)) t := by
    have h' := Module.Flat.rTensor_preserves_injective_linearMap (M := N →₀ A)
      (t • (LinearMap.id : M →ₗ[A] M)) hm
    rw [rTensor_smul, rTensor_id] at h'
    exact h'
  change Injective (t • (LinearMap.id : M ⊗[A] N →ₗ[A] M ⊗[A] N))
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective M hp z
  obtain ⟨k, hk⟩ := (ex (t • x)).mp (by rw [map_smul]; exact hz)
  obtain ⟨l, rfl⟩ := h.kernel_tensor p hn k x hk
  rw [map_smul] at hk
  exact (ex x).mpr ⟨l, reg hk⟩

/-- Descent of flatness from the localization and the principal closed subscheme. -/
theorem flat [Module.Flat R (R ⊗[A] M)] [Module.Flat A N] (ht : IsRegular t)
    (hm : IsSMulRegular M t) (f : M →ₗ[A] N) [IsLocalizedModule.Away t f] : Module.Flat A M := by
  apply Module.Flat.iff_lTensor_injective'.mpr
  intro I x y e
  have E : f.rTensor I x = f.rTensor I y := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := N) I.subtype
      Subtype.val_injective
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (f := I.subtype.lTensor N), lTensor_comp_rTensor,
      ← rTensor_comp_lTensor, LinearMap.comp_apply, LinearMap.comp_apply, e]
  have e' : AlgebraTensorModule.rTensor A I f x = AlgebraTensorModule.rTensor A I f y := E
  obtain ⟨n, hxy⟩ := IsLocalizedModule.Away.exists_of_eq t e'
  have hi : IsSMulRegular I t := IsSMulRegular.of_injective I.subtype Subtype.val_injective ht.left
  exact (h.regular_tensor hm hi).pow n hxy

lemma baseChange [Module R N] [IsScalarTower A R N] (f : M →ₗ[A] N)
    (hf : Surjective f) (hk : ∀ m, f m = 0 → ∃ x, t • x = m) : IsBaseChange R f := by
  have e : Bijective (f.liftBaseChange R) := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      obtain ⟨m, rfl⟩ := h.tensor_surj _ z
      rw [liftBaseChange_one_tmul] at hz
      exact (h.tensor_zero m).mpr (hk m hz)
    · intro n
      obtain ⟨m, rfl⟩ := hf n
      exact ⟨1 ⊗ₜ[A] m, liftBaseChange_one_tmul R f m⟩
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective _ e) (liftBaseChange_one_tmul R f)

end Residue

section Patching

variable {B X Y Z P : Type*} [CommRing B] [Algebra A B] [Algebra B R]
  [IsScalarTower A B R] [AddCommGroup X] [Module A X]
  [AddCommGroup Y] [Module A Y] [Module B Y] [IsScalarTower A B Y]
  [AddCommGroup Z] [Module A Z] [Module B Z] [IsScalarTower A B Z]
  [AddCommGroup P] [Module A P]

private lemma approximate (ha : Residue t R) (hb : Residue (algebraMap A B t) R)
    (z : B ⊗[A] P) : ∃ (p : P) (w : B ⊗[A] P), z = 1 ⊗ₜ[A] p + t • w := by
  induction z using TensorProduct.inductionOn with
  | tmul b p =>
    obtain ⟨a, h⟩ := ha.surj (algebraMap B R b)
    obtain ⟨c, hc⟩ := (hb.ker (b - algebraMap A B a)).mp
      (by rw [map_sub, ← IsScalarTower.algebraMap_apply, h, sub_self])
    refine ⟨a • p, c ⊗ₜ[A] p, ?_⟩
    rw [← smul_tmul, smul_tmul', ← add_tmul, Algebra.smul_def, Algebra.smul_def,
      mul_one, ← hc, add_sub_cancel]
  | add z z' hz hz' =>
    obtain ⟨p, w, rfl⟩ := hz
    obtain ⟨q, w', rfl⟩ := hz'
    exact ⟨p + q, w + w', by rw [tmul_add, smul_add, add_add_add_comm]⟩

private lemma lift_surj (ha : Residue t R) (hb : Residue (algebraMap A B t) R)
    (g : P →ₗ[A] Y) (hg : ∀ p y, g p = t • y → ∃ q, g q = y)
    (hd : ∀ y : Y, ∃ (n : ℕ) (w : B ⊗[A] P), g.liftBaseChange B w = t ^ n • y) :
    Surjective (g.liftBaseChange B) := by
  intro y
  obtain ⟨n, w, hw⟩ := hd y
  induction n generalizing w with
  | zero => exact ⟨w, by simpa using hw⟩
  | succ n ih =>
    obtain ⟨p, z, rfl⟩ := approximate ha hb w
    rw [map_add, liftBaseChange_one_tmul, map_smul_of_tower, pow_succ', mul_smul] at hw
    obtain ⟨q, hq⟩ := hg p (t ^ n • y - g.liftBaseChange B z)
      (by rw [smul_sub, ← hw, add_sub_cancel_right])
    exact ih (1 ⊗ₜ[A] q + z) (by rw [map_add, liftBaseChange_one_tmul, hq, sub_add_cancel])

private lemma patch_baseChange (ha : Residue t R) (hb : Residue (algebraMap A B t) R)
    (htb : IsSMulRegular B t) (hp : IsSMulRegular P t)
    (f : P →ₗ[A] X) [IsLocalizedModule.Away t f] (g : P →ₗ[A] Y)
    (e : X →ₗ[A] Z) (d : Y →ₗ[B] Z) (he : IsBaseChange B e) (hd : Injective d)
    (eq : ∀ p, e (f p) = d (g p)) (hg : ∀ p y, g p = t • y → ∃ q, g q = y) :
    IsBaseChange B g := by
  have hR : IsBaseChange R ((Algebra.linearMap B R).restrictScalars A) := by
    apply ha.baseChange _ hb.surj
    intro b h
    obtain ⟨c, hc⟩ := (hb.ker b).mp h
    exact ⟨c, by rw [Algebra.smul_def, ← hc]⟩
  have : Module.Flat R (R ⊗[A] B) := Module.Flat.of_linearEquiv hR.equiv
  have reg : IsSMulRegular (P ⊗[A] B) t :=
    IsSMulRegular.of_injective (TensorProduct.comm A P B) (TensorProduct.comm A P B).injective (ha.regular_tensor htb hp)
  let l := AlgebraTensorModule.rTensor A B f
  let j := (TensorProduct.comm A X B).trans (he.equiv.restrictScalars A)
  have E (w : P ⊗[A] B) : d (g.liftBaseChange B (TensorProduct.comm A P B w)) = j (l w) := by
    induction w using TensorProduct.inductionOn with
    | tmul p b => simp [j, l, eq]
    | add w w' hw hw' => rw [map_add, map_add, map_add, map_add, map_add, hw, hw']
  have h : Bijective (g.liftBaseChange B) := by
    constructor
    · intro x y hxy
      obtain ⟨x, rfl⟩ := (TensorProduct.comm A P B).surjective x
      obtain ⟨y, rfl⟩ := (TensorProduct.comm A P B).surjective y
      have h' : l x = l y := j.injective (by rw [← E, ← E, hxy])
      obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq t h'
      exact congrArg _ (reg.pow n hn)
    · apply lift_surj ha hb g hg
      intro y
      obtain ⟨z, hz⟩ := j.surjective (d y)
      obtain ⟨n, w, hw⟩ := IsLocalizedModule.Away.surj l t z
      exact ⟨n, TensorProduct.comm A P B w, hd (by rw [E, ← hw, map_smul, hz, map_smul_of_tower])⟩
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective _ h) (liftBaseChange_one_tmul B g)

/-- Flat module patching over an arbitrary map inducing an isomorphism
modulo a common regular element. The two projections of the module of
matching pairs are the localization and the base change, respectively. -/
theorem flatPatching (ha : Residue t R) (hb : Residue (algebraMap A B t) R)
    (ht : IsRegular t) (htb : IsRegular (algebraMap A B t))
    [Module.Flat A X] [Module.Flat B Y] (hx : Bijective (fun x : X => t • x))
    (f : P →ₗ[A] X) (g : P →ₗ[A] Y) (e : X →ₗ[A] Z) (d : Y →ₗ[B] Z)
    (he : IsBaseChange B e) (hd : IsLocalizedModule.Away t (d.restrictScalars A))
    (eq : ∀ p, e (f p) = d (g p))
    (uniq : ∀ p q, f p = f q → g p = g q → p = q)
    (lift : ∀ x y, e x = d y → ∃ p, f p = x ∧ g p = y) :
    IsLocalizedModule.Away t f ∧ IsBaseChange B g ∧ Module.Flat A P := by
  have regY : IsSMulRegular Y t := by
    have h' := Module.Flat.isSMulRegular_of_isRegular (M := Y) htb
    simpa only [IsSMulRegular, algebraMap_smul] using h'
  have inj : Injective d := by
    intro y z hy
    obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq t (f := d.restrictScalars A) hy
    exact regY.pow n hn
  have injf : Injective f := fun p q h => uniq p q h (inj (by rw [← eq, ← eq, h]))
  have hp := IsSMulRegular.of_injective f injf (show IsSMulRegular X t from hx.1)
  have hf : IsLocalizedModule.Away t f := by
    refine IsLocalizedModule.Away.mk ((Module.End.isUnit_iff _).mpr hx) ?_
      (fun x y h => ⟨0, by rw [injf h]⟩)
    intro x
    obtain ⟨n, y, hy⟩ := IsLocalizedModule.Away.surj (d.restrictScalars A) t (e x)
    obtain ⟨p, h, _⟩ := lift (t ^ n • x) y (by rw [map_smul]; exact hy)
    exact ⟨n, p, h.symm⟩
  have hg : IsBaseChange B g := by
    have regB : IsSMulRegular B t := by
      simpa only [IsSMulRegular, algebraMap_smul] using htb.left.isSMulRegular
    apply patch_baseChange ha hb regB hp f g e d he inj eq
    intro p y h
    obtain ⟨x, hx'⟩ := hx.2 (f p)
    change t • x = f p at hx'
    have regZ : IsSMulRegular Z t :=
      ((Module.End.isUnit_iff _).mp (IsLocalizedModule.Away.isUnit_algebraMap
        (d.restrictScalars A) t)).1
    obtain ⟨q, _, hq⟩ := lift x y (regZ (by
      change t • e x = t • d y
      rw [← map_smul, hx', eq, h, map_smul_of_tower]))
    exact ⟨q, hq⟩
  refine ⟨hf, hg, ?_⟩
  have hr := hg.comp (TensorProduct.isBaseChange B Y R)
  have : Module.Flat R (R ⊗[A] P) := Module.Flat.of_linearEquiv hr.equiv
  exact ha.flat ht hp f

end Patching
end Langlands.CommutativeAlgebra.BeauvilleLaszlo
