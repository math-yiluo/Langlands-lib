import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring

/-! # Characters of a subalgebra over which a symmetric algebra is integral

Let `k` be an algebraically closed field and `V` a finite-dimensional `k`-vector space. If the
symmetric algebra `S(V)` is integral over a subalgebra `A`, every `k`-algebra character of `A`
is the restriction of the evaluation `SymmetricAlgebra.lift Λ` at some linear form `Λ` on `V`.
The proof combines lying over for integral extensions with the weak Nullstellensatz. -/

set_option autoImplicit false

noncomputable section

universe u v

namespace Langlands.Algebra.SymmetricAlgebraCharacter

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Weak Nullstellensatz: a maximal ideal of a finite-type algebra over an algebraically closed
field lies in the kernel of a `k`-algebra character. -/
theorem exists_algHom_eq_zero_of_isMaximal {S : Type v} [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] (Q : Ideal S) [Q.IsMaximal] :
    ∃ φ : S →ₐ[k] k, ∀ s ∈ Q, φ s = 0 := by
  let _ : Field (S ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.FiniteType k (S ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Q) (Ideal.Quotient.mkₐ_surjective k Q)
  have : Module.Finite k (S ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (S ⧸ Q)
  have : Algebra.IsAlgebraic k (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  refine ⟨(IsAlgClosed.lift : (S ⧸ Q) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k Q), fun s hs => ?_⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hs,
    map_zero]

variable {V : Type v} [AddCommGroup V] [Module k V] [Module.Finite k V]

omit [IsAlgClosed k] in
/-- The symmetric algebra of a finite-dimensional vector space is of finite type. -/
theorem finiteType_symmetricAlgebra : Algebra.FiniteType k (SymmetricAlgebra k V) :=
  Algebra.FiniteType.equiv (inferInstance :
    Algebra.FiniteType k (MvPolynomial (Module.Free.ChooseBasisIndex k V) k))
    (SymmetricAlgebra.equivMvPolynomial (Module.Free.chooseBasis k V)).symm

omit [IsAlgClosed k] [Module.Finite k V] in
/-- An algebra character of `S(V)` is the evaluation at its restriction to `V`. -/
theorem lift_comp_ι (φ : SymmetricAlgebra k V →ₐ[k] k) :
    SymmetricAlgebra.lift (φ.toLinearMap.comp (SymmetricAlgebra.ι k V)) = φ :=
  SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => by simp)

/-- If `S(V)` is integral over a subalgebra `A`, every `k`-algebra character of `A` is the
restriction of the evaluation at some linear form on `V`. -/
theorem exists_lift_eq_of_isIntegral (A : Subalgebra k (SymmetricAlgebra k V))
    [Algebra.IsIntegral A (SymmetricAlgebra k V)] (ψ : A →ₐ[k] k) :
    ∃ Λ : V →ₗ[k] k, ∀ a : A, SymmetricAlgebra.lift Λ (a : SymmetricAlgebra k V) = ψ a := by
  have : (RingHom.ker ψ).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ψ fun c => ⟨algebraMap k A c, by simp⟩
  have hker : RingHom.ker (algebraMap A (SymmetricAlgebra k V)) ≤ RingHom.ker ψ := by
    intro a ha
    have ha0 : a = 0 := Subtype.ext ha
    rw [ha0]
    exact (RingHom.ker ψ).zero_mem
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker ψ) hker
  have := hQmax
  have := finiteType_symmetricAlgebra (k := k) (V := V)
  obtain ⟨φ, hφ⟩ := exists_algHom_eq_zero_of_isMaximal (k := k) Q
  refine ⟨φ.toLinearMap.comp (SymmetricAlgebra.ι k V), fun a => ?_⟩
  rw [lift_comp_ι]
  have hmem : a - algebraMap k A (ψ a) ∈ Q.under A := by
    rw [hQ, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  have h0 := hφ _ (Ideal.mem_comap.mp hmem)
  rw [map_sub, map_sub, ← IsScalarTower.algebraMap_apply, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h0
  exact h0

end Langlands.Algebra.SymmetricAlgebraCharacter
