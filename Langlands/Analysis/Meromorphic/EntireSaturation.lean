import Langlands.Analysis.SeveralComplex.EntireIdentity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Clearing entire scalar denominators in a family of linear equations -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

open Module Polynomial

section Algebra

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M}
  {A B T : End ℂ M}

private theorem eigen_modulo (P : M → Prop) (hP : ∀ x, P x → ∀ c : ℂ, P (A x - c • x))
    {p : ℂ[X]} (hp : p.Monic) {x : M} (hx : x ∉ S) (h : P x) (he : aeval A p x ∈ S) :
    ∃ y, y ∉ S ∧ P y ∧ ∃ c : ℂ, A y - c • y ∈ S := by
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp] at he
  generalize p.roots = r at he
  induction r using Multiset.induction_on generalizing x with
  | empty => exact (hx (by simpa using he)).elim
  | @cons c r ih =>
    by_cases hc : A x - c • x ∈ S
    · exact ⟨x, hx, h, c, hc⟩
    refine ih hc (hP x h c) ?_
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, Module.End.mul_apply,
      map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply] at he
    exact he

private theorem commute_polynomial (h : Commute A B) (p : ℂ[X]) :
    Commute A (aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add p q h₁ h₂ =>
    rw [map_add]
    exact h₁.add_right h₂
  | monomial n c =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_right c A).mul_right (h.pow_right n)

private theorem stable_shift (hA : ∀ x ∈ S, A x ∈ S) (h : Commute A B)
    (x : M) (hx : B x ∈ S) (c : ℂ) : B (A x - c • x) ∈ S := by
  have he : B (A x) = A (B x) := DFunLike.congr_fun h.symm.eq x
  rw [map_sub, map_smul, he]
  exact S.sub_mem (hA _ hx) (S.smul_mem _ hx)

/-- Modulo an invariant subspace, if two commuting operators are algebraic
on a vector, their difference cannot act on that vector by an operator
without eigenvectors on the quotient, unless the vector is already zero there. -/
theorem mem_of_algebraic_difference (hA : ∀ x ∈ S, A x ∈ S) (hB : ∀ x ∈ S, B x ∈ S)
    (hAB : Commute A B) (hAT : Commute A T) (hBT : Commute B T)
    (hT : ∀ x (c : ℂ), T x - c • x ∈ S → x ∈ S)
    {p q : ℂ[X]} (hp : p.Monic) (hq : q.Monic) {x : M}
    (hx : aeval A p x ∈ S) (hy : aeval B q x ∈ S)
    (he : A x - B x - T x ∈ S) : x ∈ S := by
  by_contra hn
  let D := A - B - T
  have hAD : Commute A D := ((Commute.refl A).sub_right hAB).sub_right hAT
  have hBD : Commute B D := (hAB.symm.sub_right (Commute.refl B)).sub_right hBT
  obtain ⟨v, hv, ⟨hd, hqv⟩, a, ha⟩ := eigen_modulo (A := A)
    (fun z => D z ∈ S ∧ aeval B q z ∈ S)
    (fun z hz c => ⟨stable_shift hA hAD z hz.1 c,
      stable_shift hA (commute_polynomial hAB q) z hz.2 c⟩) hp hn ⟨he, hy⟩ hx
  have hB' : Commute B (A - algebraMap ℂ (End ℂ M) a) :=
    hAB.symm.sub_right (Algebra.commute_algebraMap_right _ _)
  obtain ⟨u, hu, ⟨hd', ha'⟩, b, hb⟩ := eigen_modulo (A := B)
    (fun z => D z ∈ S ∧ (A - algebraMap ℂ (End ℂ M) a) z ∈ S)
    (fun z hz c => ⟨stable_shift hB hBD z hz.1 c, stable_shift hB hB' z hz.2 c⟩)
    hq hv ⟨hd, ha⟩ hqv
  apply hu (hT u (a - b) ?_)
  have hm := S.sub_mem (S.sub_mem ha' hb) hd'
  change A u - a • u - (B u - b • u) - (A u - B u - T u) ∈ S at hm
  rw [sub_smul, show T u - (a • u - b • u) =
    A u - a • u - (B u - b • u) - (A u - B u - T u) by abel]
  exact hm

end Algebra

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {V : Z → Type*} [∀ z, AddCommGroup (V z)] [∀ z, Module ℂ (V z)]

/-- Scalar multiplication of a family by a function of its parameter. -/
def familyMul (V : Z → Type*) [∀ z, AddCommGroup (V z)] [∀ z, Module ℂ (V z)]
    (f : Z → ℂ) : End ℂ (∀ z, V z) where
  toFun x z := f z • x z
  map_add' x y := funext fun z => smul_add (f z) (x z) (y z)
  map_smul' c x := funext fun z => smul_comm (f z) c (x z)

/-- Stability under multiplication by entire functions. -/
def EntireStable (S : Submodule ℂ (∀ z, V z)) : Prop :=
  ∀ f : Z → ℂ, Differentiable ℂ f → ∀ x ∈ S, familyMul V f x ∈ S

private theorem mul_ne_zero_of_entire {f g : Z → ℂ} (hf : Differentiable ℂ f) (hf₀ : f ≠ 0)
    (hg : Differentiable ℂ g) (hg₀ : g ≠ 0) : f * g ≠ 0 :=
  fun h => hg₀ (SeveralComplex.eq_zero_of_mul_eq_zero hf hf₀ hg.continuous
    (fun z => congrFun h z))

variable {S : Submodule ℂ (∀ z, V z)}

/-- Families for which one nonzero entire scalar denominator suffices to
obtain a family in `S`. No topology on the fibers is required. -/
def entireSaturation (hS : EntireStable S) : Submodule ℂ (∀ z, V z) where
  carrier := {x | ∃ d : Z → ℂ, Differentiable ℂ d ∧ d ≠ 0 ∧ familyMul V d x ∈ S}
  zero_mem' := ⟨1, differentiable_const _, one_ne_zero, by rw [map_zero]; exact S.zero_mem⟩
  add_mem' := by
    rintro x y ⟨d, hd, hd₀, hx⟩ ⟨e, he, he₀, hy⟩
    refine ⟨d * e, hd.mul he, mul_ne_zero_of_entire hd hd₀ he he₀, ?_⟩
    have heq : familyMul V (d * e) (x + y) =
        familyMul V e (familyMul V d x) + familyMul V d (familyMul V e y) := by
      funext z
      change (d z * e z) • (x z + y z) = e z • d z • x z + d z • e z • y z
      rw [smul_add, smul_smul, smul_smul, mul_comm]
    rw [heq]
    exact S.add_mem (hS e he _ hx) (hS d hd _ hy)
  smul_mem' := by
    rintro c x ⟨d, hd, hd₀, hx⟩
    exact ⟨d, hd, hd₀, by rw [map_smul]; exact S.smul_mem _ hx⟩

namespace EntireStable

variable (hS : EntireStable S)

theorem le_saturation : S ≤ entireSaturation hS := by
  intro x hx
  refine ⟨1, differentiable_const _, one_ne_zero, ?_⟩
  rwa [show familyMul V 1 x = x from funext fun z => one_smul ℂ (x z)]

theorem stable_saturation : EntireStable (entireSaturation hS) := by
  rintro f hf x ⟨d, hd, hd₀, hx⟩
  refine ⟨d, hd, hd₀, ?_⟩
  have he : familyMul V d (familyMul V f x) = familyMul V f (familyMul V d x) :=
    funext fun z => smul_comm (d z) (f z) (x z)
  rw [he]
  exact hS f hf _ hx

theorem mem_saturation_of_mul {f : Z → ℂ} (hf : Differentiable ℂ f) (hf₀ : f ≠ 0)
    {x : ∀ z, V z} (hx : familyMul V f x ∈ entireSaturation hS) :
    x ∈ entireSaturation hS := by
  obtain ⟨d, hd, hd₀, hx⟩ := hx
  refine ⟨d * f, hd.mul hf, mul_ne_zero_of_entire hd hd₀ hf hf₀, ?_⟩
  have he : familyMul V (d * f) x = familyMul V d (familyMul V f x) :=
    funext fun z => (smul_smul (d z) (f z) (x z)).symm
  rwa [he]

theorem map_saturation {A : End ℂ (∀ z, V z)} (hA : ∀ x ∈ S, A x ∈ S)
    (hc : ∀ f, Commute A (familyMul V f)) :
    ∀ x ∈ entireSaturation hS, A x ∈ entireSaturation hS := by
  rintro x ⟨d, hd, hd₀, hx⟩
  refine ⟨d, hd, hd₀, ?_⟩
  have he : familyMul V d (A x) = A (familyMul V d x) := DFunLike.congr_fun (hc d).symm.eq x
  rw [he]
  exact hA _ hx

/-- A triangular equation with nonconstant entire scalar part and commuting
algebraic operators can be solved modulo entire scalar denominators. -/
theorem mem_saturation_of_difference {A B : End ℂ (∀ z, V z)}
    (hA : ∀ x ∈ S, A x ∈ S) (hB : ∀ x ∈ S, B x ∈ S)
    (hAB : Commute A B) (hAc : ∀ f, Commute A (familyMul V f))
    (hBc : ∀ f, Commute B (familyMul V f))
    {f : Z → ℂ} (hf : Differentiable ℂ f) (hn : ∀ c, f ≠ fun _ => c)
    {p q : ℂ[X]} (hp : p.Monic) (hq : q.Monic) {x : ∀ z, V z}
    (hx : aeval A p x = 0) (hy : aeval B q x = 0)
    (he : A x - B x - familyMul V f x ∈ entireSaturation hS) :
    x ∈ entireSaturation hS := by
  refine mem_of_algebraic_difference (hS.map_saturation hA hAc) (hS.map_saturation hB hBc)
    hAB (hAc f) (hBc f) ?_ hp hq (hx ▸ (entireSaturation hS).zero_mem)
    (hy ▸ (entireSaturation hS).zero_mem) he
  intro y c h
  apply hS.mem_saturation_of_mul (hf.sub_const c) (fun h₀ => hn c
    (funext fun z => sub_eq_zero.mp (congrFun h₀ z)))
  have heq : familyMul V (fun z => f z - c) y = familyMul V f y - c • y :=
    funext fun z => sub_smul (f z) c (y z)
  rwa [heq]

end EntireStable
end Langlands.Analysis.Meromorphic
