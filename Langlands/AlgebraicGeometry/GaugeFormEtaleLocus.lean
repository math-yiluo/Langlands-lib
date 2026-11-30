import Langlands.AlgebraicGeometry.SchemeEtaleLocus
import Langlands.AlgebraicGeometry.SmoothRelationGoodPointEtale
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Etale.Kaehler

/-! # The Jacobian criterion in terms of top differential forms -/

noncomputable section

open AlgebraicGeometry CategoryTheory Module TensorProduct

namespace Langlands.AlgebraicGeometry

/-- The trivialization of the top exterior power of a free module by a basis `b` indexed by
`Fin n`: the linear equivalence `⋀[R]^n M ≃ₗ[R] R` induced by the determinant `b.det`. It sends
`v 0 ∧ ⋯ ∧ v (n - 1)` to `b.det v`, and its inverse sends `1` to the exterior product of `b`. -/
def topExteriorEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (b : Basis (Fin n) R M) : ⋀[R]^n M ≃ₗ[R] R := by
  refine LinearEquiv.ofLinearMap (exteriorPower.alternatingMapLinearEquiv b.det)
    (LinearMap.toSpanSingleton R _ (exteriorPower.ιMulti R n b)) ?_ ?_
  · apply LinearMap.ext
    intro r
    simp [LinearMap.toSpanSingleton, Basis.det_self]
  · apply exteriorPower.linearMap_ext
    apply b.ext_alternating
    intro p hp
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
    change LinearMap.toSpanSingleton R _ (exteriorPower.ιMulti R n b)
      (exteriorPower.alternatingMapLinearEquiv b.det (exteriorPower.ιMulti R n (b ∘ σ))) =
      exteriorPower.ιMulti R n (b ∘ σ)
    simp [AlternatingMap.map_perm, Basis.det_self, LinearMap.toSpanSingleton]

theorem topExteriorEquiv_apply_ιMulti {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (b : Basis (Fin n) R M) (v : Fin n → M) :
    topExteriorEquiv b (exteriorPower.ιMulti R n v) = b.det v := by
  change exteriorPower.alternatingMapLinearEquiv b.det (exteriorPower.ιMulti R n v) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

theorem topExteriorEquiv_symm_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (b : Basis (Fin n) R M) (r : R) :
    (topExteriorEquiv b).symm r = r • exteriorPower.ιMulti R n b := rfl

private lemma isUnit_of_span_singleton_eq_top {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R) {ω : M}
    (h : Submodule.span R {ω} = ⊤) : IsUnit (e ω) := by
  obtain ⟨r, hr⟩ := (Submodule.span_singleton_eq_top_iff R ω).mp h (e.symm 1)
  exact IsUnit.of_mul_eq_one_right r (by
    simpa only [map_smul, smul_eq_mul, LinearEquiv.apply_symm_apply] using congrArg e hr)

section Algebra

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

/-- For a formally smooth source over `R`, the coefficient of pullback between generators of
the two top differential lines is a unit exactly when `B` is formally étale over `A`. -/
theorem isUnit_iff_formallyEtale_of_gaugePullback [Algebra.FormallySmooth R B] {n : ℕ}
    (bA : Basis (Fin n) B (B ⊗[A] Ω[A⁄R])) (bB : Basis (Fin n) B Ω[B⁄R])
    {ωA : ⋀[B]^n (B ⊗[A] Ω[A⁄R])} {ωB : ⋀[B]^n Ω[B⁄R]} {c : B}
    (hA : Submodule.span B {ωA} = ⊤) (hB : Submodule.span B {ωB} = ⊤)
    (hc : exteriorPower.map n (KaehlerDifferential.mapBaseChange R A B) ωA = c • ωB) :
    IsUnit c ↔ Algebra.FormallyEtale A B := by
  let F := KaehlerDifferential.mapBaseChange R A B
  let eA := topExteriorEquiv bA
  let eB := topExteriorEquiv bB
  have hωA : eA ωA • exteriorPower.ιMulti B n bA = ωA := eA.symm_apply_apply ωA
  have hdet : eB (exteriorPower.map n F (exteriorPower.ιMulti B n bA)) =
      (LinearMap.toMatrix bA bB F).det := by
    rw [exteriorPower.map_apply_ιMulti]
    change exteriorPower.alternatingMapLinearEquiv bB.det (exteriorPower.ιMulti B n (F ∘ bA)) = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Basis.det_apply]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply, Function.comp_apply]
  have hcoef : eA ωA * (LinearMap.toMatrix bA bB F).det = c * eB ωB := by
    rw [← hdet, ← smul_eq_mul, ← map_smul, ← map_smul, hωA]
    simpa only [map_smul, smul_eq_mul] using congrArg eB hc
  calc
    IsUnit c ↔ IsUnit (c * eB ωB) := by
      rw [IsUnit.mul_iff, and_iff_left (isUnit_of_span_singleton_eq_top eB hB)]
    _ ↔ IsUnit (eA ωA * (LinearMap.toMatrix bA bB F).det) := by rw [hcoef]
    _ ↔ IsUnit (LinearMap.toMatrix bA bB F).det := by
      rw [IsUnit.mul_iff, and_iff_right (isUnit_of_span_singleton_eq_top eA hA)]
    _ ↔ Algebra.FormallyEtale A B := by
      constructor
      · intro h
        exact SmoothRelationGoodPoint.formallyEtale_of_bijective_mapBaseChange
          (A := R) (by
            change Function.Bijective F
            exact (LinearEquiv.ofIsUnitDet h).bijective)
      · intro h
        let := h
        exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B).isUnit_det bA bB

end Algebra

universe u

/-- For `f : X ⟶ Y` over `S`, the coefficient of pullback between local generators of the
top relative differential lines is a unit exactly at the points of the étale locus.
The relative differentials are taken over the stalk on `S` and the target differentials
are extended to the source stalk. -/
theorem mem_schemeEtaleLocus_iff_isUnit_of_gaugePullback
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [LocallyOfFinitePresentation f] [Smooth (f ≫ g)] (x : X) (n : ℕ) :
    let R := S.presheaf.stalk (g (f x))
    let A := Y.presheaf.stalk (f x)
    let B := X.presheaf.stalk x
    let : Algebra R A := (g.stalkMap (f x)).hom.toAlgebra
    let : Algebra A B := (f.stalkMap x).hom.toAlgebra
    let : Algebra R B := ((f ≫ g).stalkMap x).hom.toAlgebra
    let : IsScalarTower R A B := .of_algebraMap_eq'
      (congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp f g x))
    ∀ (_ : Basis (Fin n) B (B ⊗[A] Ω[A⁄R])) (_ : Basis (Fin n) B Ω[B⁄R])
      {ωA : ⋀[B]^n (B ⊗[A] Ω[A⁄R])} {ωB : ⋀[B]^n Ω[B⁄R]} {c : B},
      Submodule.span B {ωA} = ⊤ → Submodule.span B {ωB} = ⊤ →
      exteriorPower.map n (KaehlerDifferential.mapBaseChange R A B) ωA = c • ωB →
      (x ∈ schemeEtaleLocus f ↔ IsUnit c) := by
  intro R A B rA aB rB tower bA bB ωA ωB c hA hB hc
  have hs : ((f ≫ g).stalkMap x).hom.FormallySmooth := by
    rw [← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_top]
    trivial
  let : Algebra.FormallySmooth R B := hs
  rw [mem_schemeEtaleLocus]
  exact (isUnit_iff_formallyEtale_of_gaugePullback bA bB hA hB hc).symm

end Langlands.AlgebraicGeometry
