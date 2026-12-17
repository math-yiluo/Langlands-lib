import Langlands.Ngo.KostantDilation
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Lie.ElementCentralizer

/-! # Contraction of the nonpositive principal degrees -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Opposite
open Langlands.GroupScheme.Lie
open scoped Polynomial Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.KostantDilation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 6144

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

abbrev evalLie (a : K) := lieKernelMapLinear G ((Polynomial.aeval a : K[X] →ₐ[K] K).restrictScalars k)

abbrev constLie (x : Additive (lieKernel G K)) :=
  lieKernelMapLinear G ((Algebra.ofId K K[X]).restrictScalars k) x

theorem eval_const (a : K) (x : Additive (lieKernel G K)) :
    evalLie G a (constLie G x) = x := by
  let f := (Algebra.ofId K K[X]).restrictScalars k
  let g := (Polynomial.aeval a : K[X] →ₐ[K] K).restrictScalars k
  have he : g.comp f = AlgHom.id k K := by
    apply AlgHom.ext
    intro c
    change Polynomial.aeval a (Polynomial.C c) = c
    simp
  change Additive.ofMul (lieKernelMap G g (lieKernelMap G f x.toMul)) = _
  rw [← lieKernelMap_comp, he, lieKernelMap_id]
  rfl

theorem eval_smul (a : K) (q : K[X]) (P : Additive (lieKernel G K[X])) :
    evalLie G a (q • P) = Polynomial.eval a q • evalLie G a P := by
  rw [map_smulₛₗ]
  change Polynomial.aeval a q • _ = _
  simp

variable {G} (p : SplitPinning G)

/-- The extension of the inverse cocharacter action over the origin of the line. -/
private def Contracts (x : Additive (lieKernel G K)) (P : Additive (lieKernel G K[X])) : Prop :=
  ∀ a : Kˣ, evalLie G (a : K) P = adjoint G K (scalePoint p a⁻¹) x

private theorem contracts_grade (n : ℕ) {v : Additive (lieKernel G k)}
    (hv : v ∈ principalGrade p (-(n : ℤ))) :
    Contracts p (lieKernelMapLinear G (Algebra.ofId k K) v)
      ((Polynomial.X ^ (p.positiveScale.toNat * n) : K[X]) •
        lieKernelMapLinear G (Algebra.ofId k K[X]) v) := by
  intro a
  rw [eval_smul, Polynomial.eval_pow, Polynomial.eval_X, scale_grade p a⁻¹ hv,
    mul_neg, zpow_neg, inv_zpow, inv_inv]
  have h : p.positiveScale * n = ((p.positiveScale.toNat * n : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg p.positiveScale_pos.le]
  rw [h, zpow_natCast, Units.val_pow_eq_pow_val]
  unfold evalLie
  rw [lieKernelMapLinear_base]

private theorem exists_contracts {x : Additive (lieKernel G K)}
    (hx : x ∈ Submodule.span K (lieKernelMapLinear G (Algebra.ofId k K) ''
      (↑(⨆ n : ℕ, principalGrade p (-(n : ℤ))) : Set _))) :
    ∃ P, Contracts p x P := by
  let φ := lieKernelMapLinear G (Algebra.ofId k K)
  have hz : ∃ P, Contracts p (0 : Additive (lieKernel G K)) P := by
    exact ⟨0, fun a => by rw [map_zero, map_zero]⟩
  have ha {x y : Additive (lieKernel G K)} (hx : ∃ P, Contracts p x P)
      (hy : ∃ P, Contracts p y P) : ∃ P, Contracts p (x + y) P := by
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun a => by rw [map_add, map_add, hP a, hQ a]⟩
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, hv, rfl⟩ := hu
    refine Submodule.iSup_induction _ (motive := fun z => ∃ P, Contracts p (φ z) P) hv ?_ ?_ ?_
    · exact fun n z hz => ⟨_, contracts_grade p n hz⟩
    · rwa [map_zero]
    · intro u v hu hv
      rw [map_add]
      exact ha hu hv
  | zero => exact hz
  | add u v _ _ hu hv => exact ha hu hv
  | smul r u _ hu =>
    obtain ⟨P, hP⟩ := hu
    exact ⟨Polynomial.C r • P, fun a => by rw [eval_smul, Polynomial.eval_C, hP a, map_smul]⟩

variable {p} [IsAlgClosed K]

private theorem contracts_invariant {x : Additive (lieKernel G K)}
    {P : Additive (lieKernel G K[X])} (hP : Contracts p x P) (f : adjointInvariants G) :
    evaluation G K x f.val = evaluation G K (evalLie G 0 P) f.val := by
  let q := evaluation G K[X] P f.val
  let y := evaluation G K x f.val
  have he (a : K) : evaluation G K (evalLie G a P) f.val = Polynomial.eval a q := by
    unfold evalLie
    exact (congrArg (fun h : functionAlgebra G →ₐ[k] K => h f.val)
      (evaluation_naturality G ((Polynomial.aeval a : K[X] →ₐ[K] K).restrictScalars k) P)).trans
        (by change Polynomial.aeval a q = _; simp)
  have hr : (q - Polynomial.C y) * Polynomial.X = 0 := by
    apply Polynomial.funext
    intro a
    by_cases ha : a = 0
    · simp [ha]
    have eq : Polynomial.eval a q = y := by
      rw [← he a, show evalLie G a P = _ from hP (Units.mk0 a ha)]
      exact f.property K _ x
    simp [eq]
  have hq : q = Polynomial.C y := sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right Polynomial.X_ne_zero)
  rw [he, hq, Polynomial.eval_C]

/-- On the nonpositive part the characteristic is constant along the line
in the lowering direction, since contraction kills the added term. -/
theorem characteristic_line (h : PrincipalGradingStatement.{u}) (hc : GoodCharacteristic k p.base)
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum} (hχ : IsCharacteristicMap p χ)
    {x : Additive (lieKernel G K)}
    (hx : x ∈ Submodule.span K (lieKernelMapLinear G (Algebra.ofId k K) ''
      (↑(⨆ n : ℕ, principalGrade p (-(n : ℤ))) : Set _))) (c : K) :
    vectorPoints G K (x + c • lieKernelMapLinear G (Algebra.ofId k K) (principalMinus p)) ≫ χ =
      vectorPoints G K x ≫ χ := by
  obtain ⟨P, hP⟩ := exists_contracts p hx
  have hm : principalMinus p ∈ principalGrade p (-(↑(1 : ℕ) : ℤ)) := by
    simpa using (h k G p hc).2.1
  let Q := (Polynomial.X ^ (p.positiveScale.toNat * 1) : K[X]) •
    lieKernelMapLinear G (Algebra.ofId k K[X]) (principalMinus p)
  have hQ : Contracts p (lieKernelMapLinear G (Algebra.ofId k K) (principalMinus p)) Q :=
    contracts_grade p 1 hm
  have hR : Contracts p (x + c • lieKernelMapLinear G (Algebra.ofId k K) (principalMinus p))
      (P + Polynomial.C c • Q) := by
    intro a
    rw [map_add, eval_smul, Polynomial.eval_C, hP a, hQ a, map_add, map_smul]
  have h0 : evalLie G (0 : K) Q = 0 := by
    have hd : 0 < p.positiveScale.toNat := by have := p.positiveScale_pos; omega
    unfold Q
    rw [eval_smul, Polynomial.eval_pow, Polynomial.eval_X, mul_one, zero_pow hd.ne', zero_smul]
  obtain ⟨e, _, rfl⟩ := hχ
  unfold characteristicMapOf
  rw [vectorPoints_apply, vectorPoints_apply, ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (algSpec (CommRingCat.of k)).map
  apply Quiver.Hom.unop_inj
  ext f
  exact (contracts_invariant hR (e.symm f)).trans (by
    rw [map_add, eval_smul, h0, smul_zero, add_zero]
    exact (contracts_invariant hP (e.symm f)).symm)

end Langlands.Ngo.KostantDilation
