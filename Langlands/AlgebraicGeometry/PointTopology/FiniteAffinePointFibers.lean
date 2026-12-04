import Langlands.AlgebraicGeometry.LangWeil.FiniteAlgebraPointBound
import Langlands.AlgebraicGeometry.PointTopology.Affine
import Langlands.Representation.Exponents.FiniteActionSpectrumProof
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring

/-! # Lifting and separating complex points of a finite affine map -/

noncomputable section

open Function

namespace Langlands.AlgebraicGeometry.PointTopology.AlgPoint

variable {A B : Type*} [CommRing A] [CommRing B]
variable [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]

local notation "j" => IsScalarTower.toAlgHom ℂ A B

/-- Every complex point lifts along an injective integral map of affine complex algebras
whose target is of finite type over the complex numbers. -/
theorem surjective_precomp_of_injective_integral [Algebra.FiniteType ℂ B]
    [Algebra.IsIntegral A B] (hj : Injective (algebraMap A B)) :
    Surjective (precomp (S := ℂ) j) := by
  intro x
  let m := RingHom.ker x.toAlgHom.toRingHom
  let : m.IsMaximal := RingHom.ker_isMaximal_of_surjective x.toAlgHom.toRingHom
    (fun z => ⟨algebraMap ℂ A z, by simp⟩)
  have hm : RingHom.ker (algebraMap A B) ≤ m := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hj]
    exact bot_le
  obtain ⟨q, hq, hqm⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m hm
  let : q.IsMaximal := hq
  let := Ideal.Quotient.field q
  have : Module.Finite ℂ (B ⧸ q) := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ q)
  have : Algebra.IsIntegral ℂ (B ⧸ q) := Algebra.IsIntegral.of_finite ℂ _
  let e : ℂ ≃ₐ[ℂ] B ⧸ q :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ q)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let y : AlgPoint ℂ B ℂ := ofAlgHom (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ q))
  have hy : RingHom.ker y.toAlgHom.toRingHom = q := by
    ext b
    simp [y, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨y, ?_⟩
  apply Langlands.FiniteActionSpectrum.algHom_eq_of_ker_eq
  change (RingHom.ker y.toAlgHom.toRingHom).under A = m
  rw [hy]
  exact hqm

/-- Fibers on complex points of a finite affine map are finite. -/
theorem finite_precomp_fiber_of_moduleFinite [Module.Finite A B] (x : AlgPoint ℂ A ℂ) :
    Finite {y : AlgPoint ℂ B ℂ // precomp (S := ℂ) j y = x} := by
  let : Algebra A ℂ := x.toAlgHom.toRingHom.toAlgebra
  have : Finite (B →ₐ[A] ℂ) :=
    (Langlands.AlgebraicGeometry.LangWeil.exists_uniform_card_algHom_le A B).choose_spec ℂ |>.1
  let Y := {y : AlgPoint ℂ B ℂ // precomp (S := ℂ) j y = x}
  let F (y : Y) : B →ₐ[A] ℂ :=
    { toRingHom := y.val.toAlgHom.toRingHom
      commutes' := fun a => congrArg (fun z : AlgPoint ℂ A ℂ => z a) y.property }
  exact Finite.of_injective F fun y z hy => Subtype.ext (AlgPoint.ext
    fun b => congrArg (fun f : B →ₐ[A] ℂ => f b) hy)

/-- On the fiber through a complex point of a finite affine map, one algebra element
separates that point from every other point of the fiber. -/
theorem exists_separating_element_in_fiber [Module.Finite A B] (y : AlgPoint ℂ B ℂ) :
    ∃ b : B, ∀ z : AlgPoint ℂ B ℂ, precomp (S := ℂ) j z = precomp j y →
      z b = y b → z = y := by
  classical
  let x := precomp (S := ℂ) j y
  let I := {z : AlgPoint ℂ B ℂ // precomp j z = x}
  let y' : I := ⟨y, rfl⟩
  let : Finite I := finite_precomp_fiber_of_moduleFinite x
  let : Fintype I := Fintype.ofFinite I
  let J := (Finset.univ : Finset I).erase y'
  have hb (z : J) : ∃ b : B, z.val.val b = 0 ∧ y b ≠ 0 := by
    have hzy : z.val.val ≠ y := fun h => (Finset.ne_of_mem_erase z.property) (Subtype.ext h)
    have he : ∃ a, z.val.val a ≠ y a := by
      by_contra! h
      exact hzy (AlgPoint.ext h)
    obtain ⟨a, ha⟩ := he
    refine ⟨a - algebraMap ℂ B (z.val.val a), ?_, ?_⟩
    · rw [← AlgPoint.toAlgHom_apply, map_sub, AlgHom.commutes, AlgPoint.toAlgHom_apply]
      simp
    · rw [← AlgPoint.toAlgHom_apply, map_sub, AlgHom.commutes, AlgPoint.toAlgHom_apply]
      simpa only [Algebra.algebraMap_self, RingHom.id_apply, sub_ne_zero] using ha.symm
  choose b hzero hnonzero using hb
  let c := ∏ z : J, b z
  have hyc : y c ≠ 0 := by
    change y.toAlgHom c ≠ 0
    rw [show c = ∏ z : J, b z from rfl, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun z _ => hnonzero z
  refine ⟨c, fun z hz he => ?_⟩
  by_contra hzy
  let z' : I := ⟨z, hz⟩
  have hzJ : z' ∈ J := Finset.mem_erase.mpr ⟨fun h => hzy (congrArg Subtype.val h), Finset.mem_univ _⟩
  have hzc : z c = 0 := by
    change z.toAlgHom c = 0
    rw [show c = ∏ z : J, b z from rfl, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨z', hzJ⟩ : J)) (hzero ⟨z', hzJ⟩)
  exact hyc (he.symm.trans hzc)

end Langlands.AlgebraicGeometry.PointTopology.AlgPoint
