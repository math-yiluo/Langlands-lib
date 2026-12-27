import Langlands.LinearAlgebra.RootDatumNegation
import Langlands.LinearAlgebra.RootDatumEllipticDescent
import Langlands.GroupScheme.SplitExistence.IntegralBase
import Langlands.Endoscopy.Rigid.AnisotropicTorusH2
import Langlands.Endoscopy.LocalDuality.NormalizerCocycleLiftProof
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # A Weyl twist over the reals and its torus norm -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Reductive

open Langlands.RootDatumNegation Langlands.LinearAlgebra.RootDatumEllipticDescent
open ArchimedeanGalois
open LocalDuality.NormalizerCocycleLift (tensorAction)
open ClassFieldTheory.Local (unitsRepresentation)
open scoped TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false

/-- In the Weyl coset of an involution one can choose an involution acting on
simple coroots by the negative of a permutation. -/
theorem negative_twist {J M N : Type u} [Finite J] [AddCommGroup M] [AddCommGroup N]
    (P : RootDatum J M N) [P.IsReduced] (hspan : P.corootSpan ℤ = ⊤)
    (r : P.Aut) (hr : r * r = 1) :
    ∃ (w : P.weylGroup) (I : Type u) (_ : Fintype I) (B : Module.Basis I ℤ N) (p : I → I),
      (w.val * r) * (w.val * r) = 1 ∧ Function.Involutive p ∧
      ∀ i, (w.val * r).coweightEquiv (B i) = -B (p i) := by
  classical
  obtain ⟨b⟩ := GroupScheme.SplitExistence.nonempty_base_int P
  let a := basedProj b (r * negAut P)
  have ha : a * a = 1 := by
    unfold a
    rw [← map_mul, mul_assoc, ← mul_assoc (negAut P), negAut_comm, mul_assoc,
      negAut_mul_self, mul_one, hr, map_one]
  have hm : (a * negAut P) * r⁻¹ ∈ P.weylGroup := by
    simpa only [mul_inv_rev, negAut_inv, ← mul_assoc] using
      basedProj_mul_inv_mem b (r * negAut P)
  have hli : LinearIndependent ℤ (fun i : b.support => P.coroot i) := b.linearIndepOn_coroot
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range fun i : b.support => P.coroot i) := by
    have h : (Set.range fun i : b.support => P.coroot i) = P.coroot '' (b.support : Set J) := by
      ext
      simp
    rw [h, b.span_coroot_support, hspan]
  let B : Module.Basis b.support ℤ N := Module.Basis.mk hli hsp
  have hB (i : b.support) : B i = P.coroot i := Module.Basis.mk_apply hli hsp i
  have hb : ∀ i, i ∈ b.support ↔ a.indexEquiv i ∈ b.support := basedProj_mem b _
  let p := fun i : b.support => (⟨a.indexEquiv i, (hb i).mp i.prop⟩ : b.support)
  refine ⟨⟨_, hm⟩, b.support, inferInstance, B, p, ?_, ?_, ?_⟩
  · dsimp only
    rw [inv_mul_cancel_right, mul_assoc, ← mul_assoc (negAut P), negAut_comm, mul_assoc,
      negAut_mul_self, mul_one, ha]
  · intro i
    apply Subtype.ext
    exact congrArg (fun g : P.Aut => g.indexEquiv i) ha
  · intro i
    dsimp only
    rw [inv_mul_cancel_right, hB, hB, coweightEquiv_mul_apply]
    change -a.coweightEquiv (P.coroot i) = -P.coroot (a.indexEquiv i)
    rw [coroot_indexEquiv, ← inv_coweightEquiv_apply, inv_eq_of_mul_eq_one_left ha]

section Norm

variable {I A N : Type u} [Fintype I] [AddCommGroup A] [AddCommGroup N]

private theorem tuple_norm (τ : A →+ A)
    (hτ : ∀ x, x + τ x = 0 → ∃ y, x = y - τ y)
    (p : I → I) (hp : Function.Involutive p) (x : I → A)
    (hx : ∀ i, -τ (x (p i)) = x i) : ∃ y : I → A, ∀ i, x i = y i - τ (y (p i)) := by
  classical
  let e := Fintype.equivFin I
  have h (i : I) : ∃ y, p i = i → x i = y - τ y := by
    by_cases hi : p i = i
    · obtain ⟨y, hy⟩ := hτ (x i) (by simpa only [hi, eq_neg_iff_add_eq_zero] using (hx i).symm)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose z hz using h
  refine ⟨fun i => if e i < e (p i) then x i else if e (p i) < e i then 0 else z i, fun i => ?_⟩
  rcases lt_trichotomy (e i) (e (p i)) with h | h | h
  · simp [hp i, h, h.not_gt]
  · have hi := e.injective h.symm
    simp only [hi, lt_self_iff_false, ite_false]
    exact hz i hi
  · simpa [hp i, h, h.not_gt] using (hx i).symm

variable [DecidableEq I]

private def coords (B : Module.Basis I ℤ N) :
    A ⊗[ULift.{u} ℤ] N ≃ₗ[ULift.{u} ℤ] (I → A) :=
  let e : N ≃ₗ[ℤ] (I → ULift.{u} ℤ) :=
    B.equivFun.trans (LinearEquiv.piCongrRight fun _ => ULift.moduleEquiv.symm)
  (TensorProduct.congr (LinearEquiv.refl _ A) (e.restrictScalars (ULift.{u} ℤ))).trans
    (TensorProduct.piScalarRight _ _ _ _)

private theorem coords_apply (B : Module.Basis I ℤ N) (a : A) (n : N) (i : I) :
    coords B (a ⊗ₜ[ULift.{u} ℤ] n) i = B.repr n i • a := by
  simp only [coords, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.piScalarRight_apply, LinearEquiv.refl_apply]
  rfl

private theorem coords_map (B : Module.Basis I ℤ N) (p : I → I) (hp : Function.Involutive p)
    (τ : Module.End (ULift.{u} ℤ) A) (r : Module.End (ULift.{u} ℤ) N)
    (hr : ∀ i, r (B i) = -B (p i)) (x : A ⊗[ULift.{u} ℤ] N) (i : I) :
    coords B (TensorProduct.map τ r x) i = -τ (coords B x (p i)) := by
  have hr' (n : N) : B.repr (r n) i = -B.repr n (p i) := by
    conv_lhs => rw [← B.sum_repr n]
    conv_rhs => rw [← B.sum_repr n]
    simp only [map_sum, map_zsmul, hr, map_neg, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.neg_apply, Module.Basis.repr_self]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finsupp.single_apply, hp.eq_iff]
  induction x using TensorProduct.inductionOn with
  | tmul a n => rw [TensorProduct.map_tmul, coords_apply, coords_apply, hr', neg_smul, map_zsmul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, neg_add]

end Norm

/-- The degree zero Tate group of the real torus with a negative permutation
basis vanishes. This is the norm computation on geometric points. -/
theorem real_norm {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (e : F ≃+* ℝ) {N : Type u} [AddCommGroup N]
    (ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K) N)
    {I : Type u} [Fintype I] (B : Module.Basis I ℤ N) (p : I → I) (hp : Function.Involutive p)
    (hr : ∀ i, ψ (conj e) (B i) = -B (p i))
    (x : Additive Kˣ ⊗[ULift.{u} ℤ] N) (hx : tensorAction ψ (conj e) x = x) :
    ∃ y, x = tensorAction ψ (conj e) y + y := by
  classical
  let τ : Module.End (ULift.{u} ℤ) (Additive Kˣ) := (unitsRepresentation F K).ρ (conj e)
  have hτ (x : Additive Kˣ) (hx : x + τ x = 0) : ∃ y, x = y - τ y := by
    obtain ⟨v, hv⟩ := AnisotropicTorusH2.exists_eq_div_conj F K e (Additive.toMul x)
      (congrArg Additive.toMul hx)
    exact ⟨Additive.ofMul v, Additive.toMul.injective hv⟩
  have h (i : I) : -τ (coords B x (p i)) = coords B x i := by
    rw [← coords_map B p hp τ _ hr]
    exact congrArg (fun y => coords B y i) hx
  obtain ⟨y, hy⟩ := tuple_norm τ.toAddMonoidHom hτ p hp (coords B x) h
  refine ⟨(coords B).symm y, (coords B).injective ?_⟩
  funext i
  have he (z : Additive Kˣ ⊗[ULift.{u} ℤ] N) :
      coords B (tensorAction ψ (conj e) z) i = -τ (coords B z (p i)) :=
    coords_map B p hp τ _ hr z i
  rw [map_add, Pi.add_apply, he, LinearEquiv.apply_symm_apply,
    add_comm, ← sub_eq_add_neg]
  exact hy i

/-- A norm criterion for splitting a possibly unnormalized additive two-cocycle
on a group generated by one involution. -/
theorem order_two_coboundary {Γ A : Type*} [Group Γ] [AddCommGroup A]
    (s : Γ) (hs : s * s = 1) (h : ∀ σ, σ = 1 ∨ σ = s)
    (r : Γ → A → A) (h1 : ∀ x, r 1 x = x) (hadd : ∀ x y, r s (x + y) = r s x + r s y)
    (hn : ∀ x, r s x = x → ∃ y, x = r s y + y)
    (c : Γ × Γ → A) (hc : ∀ a b d, c (a * b, d) + c (a, b) = r a (c (b, d)) + c (a, b * d)) :
    ∃ f : Γ → A, ∀ a b, c (a, b) = r a (f b) - f (a * b) + f a := by
  classical
  have hl (a) : c (1, a) = c (1, 1) := by
    have H := hc 1 1 a
    rw [one_mul, one_mul, h1] at H
    exact (add_left_cancel H).symm
  have hr (a) : c (a, 1) = r a (c (1, 1)) := by
    have H := hc a 1 1
    rw [mul_one, mul_one] at H
    exact add_right_cancel H
  have hf : r s (c (s, s) + c (1, 1)) = c (s, s) + c (1, 1) := by
    have H := hc s s s
    rw [hs, hl s, hr s] at H
    rw [hadd, ← H, add_comm]
  obtain ⟨y, hy⟩ := hn _ hf
  let f (a : Γ) := if a = 1 then c (1, 1) else y
  refine ⟨f, fun a b => ?_⟩
  have hf1 : f 1 = c (1, 1) := ite_eq_left rfl
  by_cases ha : a = 1
  · rw [ha, hl, one_mul, h1, sub_self, zero_add, hf1]
  by_cases hb : b = 1
  · rw [hb, hr, mul_one, hf1, sub_add_cancel]
  have hsa := (h a).resolve_left ha
  have hsb := (h b).resolve_left hb
  subst a b
  rw [hs, hf1, show f s = y from ite_eq_right ha]
  rw [show r s y - c (1, 1) + y = r s y + y - c (1, 1) by abel, ← hy, add_sub_cancel_right]

end Langlands.Endoscopy.Rigid.Reductive
