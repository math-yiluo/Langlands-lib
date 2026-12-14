import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAdelic
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateProjectiveProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayExtension
import Langlands.Algebra.AdelicConjugacySplitChart
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Adelic assembly by conjugacy of a primitive operator -/
noncomputable section
set_option autoImplicit false
open NumberField Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates
open Langlands.CentralSimple
open Langlands.Shimura.AlgebraInvolution (changeCoefficients changeCoefficients_tmul)
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount
private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

variable {M F L : Type} [Field M] [NumberField M] [CommRing F] [Algebra ℚ F]
    [Field L] [Algebra ℚ L]

private def tenEnd (F M : Type) [CommRing F] [Algebra ℚ F] [Field M] [NumberField M] :
    F ⊗[ℚ] Module.End ℚ M ≃ₐ[F] Module.End F (F ⊗[ℚ] M) :=
  AlgEquiv.ofBijective _ (virtualProjectiveEnd ℚ F M)

private theorem tenEnd_tmul (a c : F) (u : Module.End ℚ M) (x : M) :
    tenEnd F M (a ⊗ₜ[ℚ] u) (c ⊗ₜ[ℚ] x) = (a * c) ⊗ₜ[ℚ] u x := by
  change (a • u.baseChange F) (c ⊗ₜ[ℚ] x) = _
  simp [TensorProduct.smul_tmul']

private theorem tenEnd_mul (t : M) (x : F ⊗[ℚ] M) :
    tenEnd F M ((1 : F) ⊗ₜ[ℚ] Algebra.lmul ℚ M t) x = (1 ⊗ₜ[ℚ] t) * x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, mul_add]
  | tmul a m => rw [tenEnd_tmul, Algebra.TensorProduct.tmul_mul_tmul]; rfl

private theorem transferConj {A B : Type} [Ring A] [Ring B] (e : A ≃+* B) (x y : Aˣ)
    (h : IsConj (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y)) : IsConj x y := by
  have h' := (Units.map e.symm.toMonoidHom).map_isConj h
  have he (z : Aˣ) : Units.map e.symm.toMonoidHom (Units.map e.toMonoidHom z) = z :=
    Units.ext (e.symm_apply_apply _)
  rwa [he, he] at h'

set_option maxHeartbeats 850000 in
private theorem localConj (q : F →ₐ[ℚ] L) (a : (Module.End ℚ M)ˣ)
    (z : (F ⊗[ℚ] Module.End ℚ M)ˣ) (π : F ⊗[ℚ] M →ₗ[ℚ] L ⊗[ℚ] M)
    (hp : Function.Surjective π) (hs : ∀ (c : F) x, π (c • x) = q c • π x)
    (hz : ∀ x, π (tenEnd F M z.val x) = tenEnd L M (1 ⊗ₜ[ℚ] a.val) (π x)) :
    IsConj (extendUnit L a) (Units.map (changeCoefficients (A := Module.End ℚ M) q).toMonoidHom z) := by
  let P := changeCoefficients (A := M) q
  let Q := changeCoefficients (A := Module.End ℚ M) q
  let i : M →ₐ[ℚ] F ⊗[ℚ] M := Algebra.TensorProduct.includeRight
  let u := LinearMap.liftBaseChange L (π.comp i.toLinearMap)
  have hu (x) : u (P x) = π x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul c x =>
      rw [show P (c ⊗ₜ[ℚ] x) = q c ⊗ₜ[ℚ] x from changeCoefficients_tmul _ _ _]
      change q c • π ((1 : F) ⊗ₜ[ℚ] x) = _
      rw [← hs, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have sur : Function.Surjective u := fun y => by
    obtain ⟨x, rfl⟩ := hp y
    exact ⟨P x, hu x⟩
  let e := LinearEquiv.ofBijective u ⟨LinearMap.injective_iff_surjective.mpr sur, sur⟩
  let v : (Module.End L (L ⊗[ℚ] M))ˣ :=
    ⟨e.toLinearMap, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply, LinearMap.ext e.symm_apply_apply⟩
  have compat (y : F ⊗[ℚ] Module.End ℚ M) (x : F ⊗[ℚ] M) :
      tenEnd L M (Q y) (P x) = P (tenEnd F M y x) := by
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
    | tmul c f =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul d m => simp only [P, Q, changeCoefficients_tmul, tenEnd_tmul, map_mul]
  apply transferConj (tenEnd L M).toRingEquiv
  apply IsConj.symm
  apply isConj_iff.mpr
  refine ⟨v, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  change u * tenEnd L M (Q z.val) = tenEnd L M ((1 : L) ⊗ₜ[ℚ] a.val) * u
  ext m
  have he := congrArg u (compat z.val (1 ⊗ₜ[ℚ] m))
  rw [hu, hz, ← hu, show P (1 ⊗ₜ[ℚ] m) = (1 : L) ⊗ₜ[ℚ] m by simp [P, changeCoefficients_tmul]] at he
  exact he

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

variable {p : ℕ}
local notation "Af" => PrimeToFiniteAdeles p
local notation "EndM" => Module.End ℚ M

set_option maxHeartbeats 1300000 in
private theorem adelicConj (b : PowerBasis ℚ M) (a : (EndM)ˣ)
    (ha : a.val = Algebra.lmul ℚ M b.gen) (z : (Af ⊗[ℚ] EndM)ˣ)
    (h : ∀ w : PrimeToFinitePlace p, IsConj (extendUnit ℚ_[placePrime p w] a)
      (Units.map (changeCoefficients (A := EndM) (padicEval p w)).toMonoidHom z)) :
    IsConj (extendUnit Af a) z := by
  apply VirtualAway.isConj_of_adelic
  · intro y hy
    let e := (Algebra.TensorProduct.lid ℚ EndM).trans (LinearMap.toMatrixAlgEquiv b.basis)
    apply isConj_adelic_of_local_isConj e a y
    · rw [ha]
      change (LinearMap.toMatrixAlgEquiv b.basis ((1 : ℚ) • Algebra.lmul ℚ M b.gen)).charpoly.Separable
      rw [one_smul]
      change (Algebra.leftMulMatrix b.basis b.gen).charpoly.Separable
      rw [charpoly_leftMulMatrix]
      exact Algebra.IsSeparable.isSeparable ℚ b.gen
    intro v
    convert hy v using 1
    apply Units.ext
    change changeCoefficients (adeleProjection ℚ v) ((1 : Adeles ℚ) ⊗ₜ[ℚ] a.val) = _
    rw [changeCoefficients_tmul, map_one]
    rfl
  intro w
  let e := Algebra.TensorProduct.congr (placeEquiv p w) (AlgEquiv.refl : EndM ≃ₐ[ℚ] EndM)
  apply transferConj e.toRingEquiv
  have hl : Units.map e.toRingEquiv.toMonoidHom (extendUnit (FiniteCompletion ℚ w.val) a) =
      extendUnit ℚ_[placePrime p w] a := by
    apply Units.ext
    change e ((1 : FiniteCompletion ℚ w.val) ⊗ₜ[ℚ] a.val) = _
    change placeEquiv p w 1 ⊗ₜ[ℚ] a.val = _
    rw [map_one]
    rfl
  have hr (x : Af ⊗[ℚ] EndM) : e (VirtualAway.component w x) = changeCoefficients (padicEval p w) x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c x =>
      change e (changeCoefficients (eval p w) (c ⊗ₜ[ℚ] x)) = _
      rw [changeCoefficients_tmul, changeCoefficients_tmul]
      rfl
  rw [hl, show Units.map e.toRingEquiv.toMonoidHom (Units.map (VirtualAway.component w).toMonoidHom z) =
    Units.map (changeCoefficients (A := EndM) (padicEval p w)).toMonoidHom z from Units.ext (hr z.val)]
  exact h w


set_option maxHeartbeats 1500000 in
private theorem conjugateField (ρ : M →ₐ[ℚ] Module.End Af (Af ⊗[ℚ] M))
    (h : ∀ w : PrimeToFinitePlace p, ∃ π : Af ⊗[ℚ] M →ₗ[ℚ] (ℚ_[placePrime p w] ⊗[ℚ] M),
      Function.Surjective π ∧ (∀ (a : Af) x, π (a • x) = padicEval p w a • π x) ∧
      ∀ t x, π (ρ t x) = ((1 : ℚ_[placePrime p w]) ⊗ₜ[ℚ] t) * π x) :
    ∃ e : (Af ⊗[ℚ] M) ≃ₗ[Af] (Af ⊗[ℚ] M), ∀ t x, ρ t (e x) = e ((1 ⊗ₜ[ℚ] t) * x) := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ M
  let i : M →ₐ[ℚ] Af ⊗[ℚ] M := Algebra.TensorProduct.includeRight
  let μ := (Algebra.lmul Af (Af ⊗[ℚ] M)).restrictScalars ℚ |>.comp i
  suffices ∃ e : (Af ⊗[ℚ] M) ≃ₗ[Af] (Af ⊗[ℚ] M), ∀ x, ρ b.gen (e x) = e (μ b.gen x) by
    obtain ⟨e, he⟩ := this
    have H : ρ = (e.conjAlgEquiv ℚ).toAlgHom.comp μ := by
      apply b.algHom_ext
      apply LinearMap.ext
      intro x
      change ρ b.gen x = e (μ b.gen (e.symm x))
      rw [← he, e.apply_symm_apply]
    refine ⟨e, fun t x => ?_⟩
    rw [H]
    change e (μ t (e.symm (e x))) = _
    rw [e.symm_apply_apply]
    rfl
  by_cases hg : b.gen = 0
  · exact ⟨LinearEquiv.refl _ _, fun x => by simp [hg]⟩
  let t := Units.mk0 _ hg
  let a := Units.map (Algebra.lmul ℚ M).toMonoidHom t
  let z : (Af ⊗[ℚ] EndM)ˣ := Units.map (tenEnd Af M).symm.toMonoidHom (Units.map ρ.toMonoidHom t)
  have hz : tenEnd Af M z.val = ρ b.gen := (tenEnd Af M).apply_symm_apply _
  have HC : IsConj (extendUnit Af a) z := by
    apply adelicConj b a rfl
    intro w
    obtain ⟨π, hp, hs, he⟩ := h w
    apply localConj (padicEval p w) a z π hp hs
    intro x
    rw [hz, he]
    exact (tenEnd_mul b.gen (π x)).symm
  obtain ⟨v, hv⟩ := isConj_iff.mp HC
  rw [mul_inv_eq_iff_eq_mul] at hv
  have hw := congrArg (fun y => tenEnd Af M (Units.val y)) hv
  change tenEnd Af M (v.val * (1 ⊗ₜ[ℚ] Algebra.lmul ℚ M b.gen)) = tenEnd Af M (z.val * v.val) at hw
  rw [map_mul, map_mul, hz] at hw
  refine ⟨LinearMap.GeneralLinearGroup.toLinearEquiv (Units.map (tenEnd Af M).toMonoidHom v), fun x => ?_⟩
  have hx := LinearMap.congr_fun hw.symm x
  simp only [Module.End.mul_apply, tenEnd_mul] at hx
  exact hx

set_option maxHeartbeats 1200000 in
theorem virtualAdelicField {p : ℕ} {M V : Type} [Field M] [NumberField M]
    [AddCommGroup V] [Module ℚ V] [Module (PrimeToFiniteAdeles p) V]
    [IsScalarTower ℚ (PrimeToFiniteAdeles p) V]
    (ρ : M →ₐ[ℚ] Module.End (PrimeToFiniteAdeles p) V) : VirtualAdelicFieldStatement ρ := by
  rintro ⟨e⟩ h
  let r := (e.symm.conjAlgEquiv ℚ).toAlgHom.comp ρ
  have he (t : M) (x) : e (r t x) = ρ t (e x) := e.apply_symm_apply _
  obtain ⟨u, hu⟩ := conjugateField r (by
    intro w
    obtain ⟨π, hp, hs, ht⟩ := h w
    refine ⟨π.comp (e.restrictScalars ℚ).toLinearMap, hp.comp e.surjective, ?_, ?_⟩
    · intro a x
      change π (e (a • x)) = padicEval p w a • π (e x)
      rw [map_smul, hs]
    · intro t x
      change π (e (r t x)) = _
      rw [he, ht]; rfl)
  refine ⟨u.trans e, fun t x => ?_⟩
  simp only [LinearEquiv.trans_apply, ← he, hu]

end Langlands.Shimura.PEL.KottwitzPointCount
