import Mathlib.RingTheory.Kaehler.TensorProduct

/-! # Relative differentials on a pushout of algebras -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Langlands.Algebra

open KaehlerDifferential

section OneFactor

variable (R S A P : Type*) [CommRing R] [CommRing S] [CommRing A] [CommRing P]
  [Algebra R S] [Algebra R A] [Algebra R P] [Algebra S P] [Algebra A P]
  [IsScalarTower R S P] [IsScalarTower R A P]
  [pushout : Algebra.IsPushout R S A P]

/-- Forget derivatives along `S` in the pushout. -/
def relativeDifferentialProjection : Ω[P⁄R] →ₗ[P] Ω[P⁄S] := KaehlerDifferential.map R S P P

@[simp]
lemma relativeDifferentialProjection_D (p : P) :
    relativeDifferentialProjection R S P (D R P p) = D S P p := by
  change KaehlerDifferential.map R S P P (D R P p) = _
  rw [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]

/-- Include the differentials from the `A` factor using base change along `S`. -/
def relativeDifferentialSection : Ω[P⁄S] →ₗ[P] Ω[P⁄R] :=
  ((KaehlerDifferential.map R R A P).liftBaseChange P).comp
    (tensorKaehlerEquiv R S A P).symm.toLinearMap

@[simp]
lemma relativeDifferentialSection_D (a : A) :
    relativeDifferentialSection R S A P (D S P (algebraMap A P a)) = D R P (algebraMap A P a) := by
  let e := tensorKaehlerEquiv R S A P
  have he : e.symm (D S P (algebraMap A P a)) = (1 : P) ⊗ₜ[A] D R A a := by
    apply e.symm_apply_eq.mpr
    dsimp only [e]
    rw [tensorKaehlerEquiv_tmul_D, one_smul]
  change (KaehlerDifferential.map R R A P).liftBaseChange P (e.symm (D S P (algebraMap A P a))) = _
  rw [he, LinearMap.liftBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

include pushout in
/-- Linear maps out of `Ω[P/S]` are determined by the derivatives of the other factor. -/
lemma relativeDifferential_ext {M : Type*} [AddCommGroup M] [Module P M]
    {f g : Ω[P⁄S] →ₗ[P] M}
    (h : ∀ a : A, f (D S P (algebraMap A P a)) = g (D S P (algebraMap A P a))) : f = g := by
  let : Module S M := Module.compHom M (algebraMap S P)
  let : IsScalarTower S P M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  apply Derivation.liftKaehlerDifferential_unique
  apply Derivation.ext
  intro z
  change f (D S P z) = g (D S P z)
  induction z using pushout.out.inductionOn with
  | tmul a => exact h a
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul s x hx => rw [Derivation.map_smul, ← IsScalarTower.algebraMap_smul P s, map_smul, map_smul, hx]

/-- In the scalar-extension description, the derivative of a product of the
two algebra factors is the pure tensor of the scalar with the derivative. -/
lemma tensorKaehlerEquivBase_D_mul (s : S) (a : A) :
    tensorKaehlerEquivBase R S A P (s ⊗ₜ[R] D R A a) = D S P (algebraMap S P s * algebraMap A P a) := by
  rw [tensorKaehlerEquivBase_tmul, KaehlerDifferential.map_D, Derivation.leibniz,
    Derivation.map_algebraMap, smul_zero, add_zero, IsScalarTower.algebraMap_smul]

end OneFactor

section BothFactors

variable (R A B P : Type*) [CommRing R] [CommRing A] [CommRing B] [CommRing P]
  [Algebra R A] [Algebra R B] [Algebra R P] [Algebra A P] [Algebra B P]
  [IsScalarTower R A P] [IsScalarTower R B P]
  [Algebra.IsPushout R A B P]

local instance swappedPushout : Algebra.IsPushout R B A P :=
  (inferInstance : Algebra.IsPushout R A B P).symm

/-- Relative differentials of a pushout split into the two factors. The maps
to the factors are the projections to differentials relative to the opposite factor. -/
def kaehlerPushoutEquiv : Ω[P⁄R] ≃ₗ[P] Ω[P⁄B] × Ω[P⁄A] := by
  let pA := relativeDifferentialProjection R B P
  let pB := relativeDifferentialProjection R A P
  let sA := relativeDifferentialSection R B A P
  let sB := relativeDifferentialSection R A B P
  have hAA : pA.comp sA = LinearMap.id := by
    apply relativeDifferential_ext R B A P
    intro a
    change pA (sA (D B P (algebraMap A P a))) = D B P (algebraMap A P a)
    simp only [pA, sA, relativeDifferentialSection_D, relativeDifferentialProjection_D]
  have hBB : pB.comp sB = LinearMap.id := by
    apply relativeDifferential_ext R A B P
    intro b
    change pB (sB (D A P (algebraMap B P b))) = D A P (algebraMap B P b)
    simp only [pB, sB, relativeDifferentialSection_D, relativeDifferentialProjection_D]
  have hAB : pA.comp sB = 0 := by
    apply relativeDifferential_ext R A B P
    intro b
    change pA (sB (D A P (algebraMap B P b))) = 0
    simp only [pA, sB, relativeDifferentialSection_D, relativeDifferentialProjection_D, Derivation.map_algebraMap]
  have hBA : pB.comp sA = 0 := by
    apply relativeDifferential_ext R B A P
    intro a
    change pB (sA (D B P (algebraMap A P a))) = 0
    simp only [pB, sA, relativeDifferentialSection_D, relativeDifferentialProjection_D, Derivation.map_algebraMap]
  refine LinearEquiv.ofLinearMap (pA.prod pB) (sA.coprod sB) ?_ ?_
  · apply LinearMap.ext
    rintro ⟨x, y⟩
    change (pA (sA x + sB y), pB (sA x + sB y)) = (x, y)
    rw [map_add, map_add]
    change ((pA.comp sA) x + (pA.comp sB) y, (pB.comp sA) x + (pB.comp sB) y) = _
    rw [hAA, hAB, hBA, hBB]
    simp
  · let E := (sA.coprod sB).comp (pA.prod pB)
    have hA (a : A) : E (D R P (algebraMap A P a)) = D R P (algebraMap A P a) := by
      change sA (pA (D R P (algebraMap A P a))) + sB (pB (D R P (algebraMap A P a))) = _
      simp only [pA, pB, sA, relativeDifferentialProjection_D, Derivation.map_algebraMap,
        relativeDifferentialSection_D, map_zero, add_zero]
    have hB (b : B) : E (D R P (algebraMap B P b)) = D R P (algebraMap B P b) := by
      change sA (pA (D R P (algebraMap B P b))) + sB (pB (D R P (algebraMap B P b))) = _
      simp only [pA, pB, sB, relativeDifferentialProjection_D, Derivation.map_algebraMap,
        relativeDifferentialSection_D, map_zero, zero_add]
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro z
    change E (D R P z) = D R P z
    induction z using (inferInstance : Algebra.IsPushout R A B P).out.inductionOn with
    | tmul b => exact hB b
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul a x hx =>
      rw [Algebra.smul_def, Derivation.leibniz, map_add, map_smul, map_smul, hx, hA]

@[simp]
lemma kaehlerPushoutEquiv_D (p : P) :
    kaehlerPushoutEquiv R A B P (D R P p) = (D B P p, D A P p) := by
  change (relativeDifferentialProjection R B P (D R P p), relativeDifferentialProjection R A P (D R P p)) = _
  rw [relativeDifferentialProjection_D, relativeDifferentialProjection_D]

/-- Express the two relative factors as scalar extensions of the
original section modules. -/
def kaehlerPushoutTensorEquiv : Ω[P⁄R] ≃ₗ[R] (Ω[A⁄R] ⊗[R] B) × (A ⊗[R] Ω[B⁄R]) :=
  ((kaehlerPushoutEquiv R A B P).restrictScalars R).trans
    (LinearEquiv.prodCongr
      (((tensorKaehlerEquivBase R B A P).symm.restrictScalars R).trans
        (TensorProduct.comm R B Ω[A⁄R]))
      ((tensorKaehlerEquivBase R A B P).symm.restrictScalars R))

/-- The degree-zero exterior differential on the product has the two
standard components of the tensor product differential. -/
lemma kaehlerPushoutTensorEquiv_D_mul (a : A) (b : B) :
    kaehlerPushoutTensorEquiv R A B P (D R P (algebraMap A P a * algebraMap B P b)) =
      (D R A a ⊗ₜ[R] b, a ⊗ₜ[R] D R B b) := by
  let p := algebraMap A P a * algebraMap B P b
  have ha : (tensorKaehlerEquivBase R B A P).symm (D B P p) = b ⊗ₜ[R] D R A a := by
    apply (tensorKaehlerEquivBase R B A P).symm_apply_eq.mpr
    rw [tensorKaehlerEquivBase_D_mul, mul_comm (algebraMap B P b)]
  have hb : (tensorKaehlerEquivBase R A B P).symm (D A P p) = a ⊗ₜ[R] D R B b :=
    (tensorKaehlerEquivBase R A B P).symm_apply_eq.mpr (tensorKaehlerEquivBase_D_mul R A B P a b).symm
  change (LinearEquiv.prodCongr
      (((tensorKaehlerEquivBase R B A P).symm.restrictScalars R).trans (TensorProduct.comm R B Ω[A⁄R]))
      ((tensorKaehlerEquivBase R A B P).symm.restrictScalars R)) (kaehlerPushoutEquiv R A B P (D R P p)) = _
  rw [kaehlerPushoutEquiv_D]
  change (TensorProduct.comm R B Ω[A⁄R] ((tensorKaehlerEquivBase R B A P).symm (D B P p)),
    (tensorKaehlerEquivBase R A B P).symm (D A P p)) = _
  rw [ha, hb, TensorProduct.comm_tmul]

end BothFactors

end Langlands.Algebra
