import Langlands.Algebra.SemisimpleScalarExtensionProof
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Commuting actions of a central simple algebra and an extension field -/

noncomputable section

namespace Langlands.CentralSimple

open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {K F A B : Type*} [Field K] [Field F] [Ring A] [Ring B] [Algebra K F] [Algebra K A]
    [Algebra ℚ F] [Algebra ℚ B]
    (i : F →+* B) (j : A →+* B)
    (hc : ∀ b a, Commute (i b) (j a))
    (he : ∀ k : K, i (algebraMap K F k) = j (algebraMap K A k))

/-- The two actions together define a rational algebra action of the
balanced tensor product, even when the target has no given K-algebra structure. -/
def jointAction : (F ⊗[K] A) →ₐ[ℚ] B := by
  let u := i.comp (algebraMap K F)
  let C := Subring.centralizer (Set.range u)
  have hi (b : F) : i b ∈ C := by
    rintro _ ⟨k, rfl⟩
    change i _ * i _ = i _ * i _
    rw [← map_mul, ← map_mul, mul_comm]
  let c : K →+* C := u.codRestrict C (fun k => hi (algebraMap K F k))
  letI : Algebra K C := c.toAlgebra' fun k x => Subtype.ext (x.property _ ⟨k, rfl⟩)
  let f : F →ₐ[K] C := { i.codRestrict C hi with commutes' := fun _ => rfl }
  have hj (a : A) : j a ∈ C := by
    rintro _ ⟨k, rfl⟩
    exact hc (algebraMap K F k) a
  let g : A →ₐ[K] C := { j.codRestrict C hj with
    commutes' := fun k => Subtype.ext (he k).symm }
  exact (C.subtype.comp (Algebra.TensorProduct.lift f g
    (fun b a => Subtype.ext (hc b a))).toRingHom).toRatAlgHom

theorem jointAction_tmul (b : F) (a : A) :
    jointAction i j hc he (b ⊗ₜ[K] a) = i b * j a := rfl

variable [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]

theorem jointAction_injective [Nontrivial B] : Function.Injective (jointAction i j hc he) := by
  let : IsSimpleRing (F ⊗[K] A) := isSimpleRing_baseChange K A F
  exact (jointAction i j hc he).toRingHom.injective

private theorem scalar_semisimple (L D : Type*) [Field L] [Algebra ℚ L] [Ring D]
    [Algebra ℚ D] [IsSimpleRing D] [FiniteDimensional ℚ D] :
    IsSemisimpleRing (L ⊗[ℚ] D) := by
  have h := (IsSimpleRing.isSemisimpleRing_iff_isArtinianRing (R := D)).mpr
    (IsArtinianRing.of_finite ℚ D)
  let Z := ↥(Subring.center D)
  let : Field Z := (IsSimpleRing.isField_center D).toField
  let : Algebra ℚ Z := (Subalgebra.center ℚ D).algebra
  let : FiniteDimensional ℚ Z := inferInstanceAs (Module.Finite ℚ (Subalgebra.center ℚ D))
  let : Algebra.FormallyEtale ℚ Z := Algebra.FormallyEtale.of_isSeparable ℚ Z
  exact Langlands.Algebra.semisimpleScalarExtension ℚ L D h (Or.inr (by
    change Algebra.Etale ℚ Z
    exact ⟨‹Algebra.FormallyEtale ℚ Z›, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩))

/-- The algebra of the two commuting actions stays semisimple over
any characteristic-zero coefficient field. -/
theorem joint_semisimple (L : Type*) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ F] :
    IsSemisimpleRing (L ⊗[ℚ] (F ⊗[K] A)) := by
  let : IsSimpleRing (F ⊗[K] A) := isSimpleRing_baseChange K A F
  let : FiniteDimensional ℚ (F ⊗[K] A) := Module.Finite.trans (R := ℚ) (A := F) (M := F ⊗[K] A)
  exact scalar_semisimple L _

end Langlands.CentralSimple
