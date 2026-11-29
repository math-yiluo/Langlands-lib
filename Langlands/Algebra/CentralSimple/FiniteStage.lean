import Langlands.Algebra.CentralSimpleTensor
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-! # Finite stages of central simple algebras over algebraic extensions -/

noncomputable section

universe u v

open scoped TensorProduct
open MulOpposite

namespace Langlands.CentralSimple

section Coefficients

variable {k K A : Type u} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra K A]
  {I : Type v} [Fintype I] (F : IntermediateField k K) (b : Module.Basis I K A)
  (hOne : ∀ i, b.repr 1 i ∈ F) (hMul : ∀ i j l, b.repr (b i * b j) l ∈ F)

private def coefficientAlgebra : Subalgebra F A where
  carrier := {x | ∀ i, b.repr x i ∈ F}
  algebraMap_mem' r := by
    intro i
    rw [IsScalarTower.algebraMap_apply F K A, Algebra.algebraMap_eq_smul_one,
      map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact F.mul_mem r.property (hOne i)
  zero_mem' := by
    intro i
    change b.repr (0 : A) i ∈ F
    simpa only [map_zero, Finsupp.zero_apply] using F.zero_mem
  add_mem' := by
    intro x y hx hy i
    change b.repr (x + y) i ∈ F
    rw [map_add, Finsupp.add_apply]
    exact F.add_mem (hx i) (hy i)
  one_mem' := hOne
  mul_mem' := by
    intro x y hx hy l
    change b.repr (x * y) l ∈ F
    have he : x * y = ∑ i : I, ∑ j : I,
        (b.repr x i * b.repr y j) • (b i * b j) := by
      conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_comm (b.repr y j) (b.repr x i)]
    rw [he]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact F.sum_mem (fun i _ => F.sum_mem (fun j _ =>
      F.mul_mem (F.mul_mem (hx i) (hy j)) (hMul i j l)))

local notation "D" => coefficientAlgebra F b hOne hMul

private theorem coe_coefficient_smul (c : F) (x : D) :
    (↑(c • x) : A) = (c : K) • (x : A) :=
  (IsScalarTower.algebraMap_smul K c (x : A)).symm

private def coefficientVector (i : I) : D := ⟨b i, by
  classical
  intro j
  change b.repr (b i) j ∈ F
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split <;> simp⟩

private theorem coefficientBasis_exists :
    ∃ b₀ : Module.Basis I F D, ∀ i, (b₀ i : A) = b i := by
  classical
  let v := coefficientVector F b hOne hMul
  have hv (i : I) : (v i : A) = b i := rfl
  have hind : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hh := congrArg (D).val hg
    rw [map_sum, map_zero] at hh
    simp only [Subalgebra.val_apply, coe_coefficient_smul, hv] at hh
    exact Subtype.ext (Fintype.linearIndependent_iff.mp b.linearIndependent _ hh i)
  have hspan : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro x _
    let g (i : I) : F := ⟨b.repr (x : A) i, x.property i⟩
    have he : ∑ i, g i • v i = x := by
      apply Subtype.ext
      change (D).val (∑ i, g i • v i) = (D).val x
      simp only [map_sum, Subalgebra.val_apply, coe_coefficient_smul, hv]
      exact b.sum_repr (x : A)
    rw [← he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  exact ⟨Module.Basis.mk hind hspan, fun i => by rw [Module.Basis.mk_apply, hv]⟩

private theorem exists_baseChangeEquiv (b₀ : Module.Basis I F D)
    (hb₀ : ∀ i, (b₀ i : A) = b i) : Nonempty (K ⊗[F] D ≃ₐ[K] A) := by
  let f : K ⊗[F] D →ₐ[K] A := (D).val.liftEquiv F K D A
  let bt := Algebra.TensorProduct.basis K b₀
  let g := bt.repr.trans b.repr.symm
  have hg (i : I) : g (bt i) = b i := by
    simp only [g, LinearEquiv.trans_apply, Module.Basis.repr_self]
    exact b.repr_symm_single_one i
  have he : f.toLinearMap = g.toLinearMap := by
    apply bt.ext
    intro i
    change f (bt i) = g (bt i)
    rw [hg, show bt i = (1 : K) ⊗ₜ[F] b₀ i from Algebra.TensorProduct.basis_apply b₀ i]
    dsimp only [f]
    rw [AlgHom.liftEquiv_tmul, one_smul, Subalgebra.val_apply, hb₀]
  exact ⟨AlgEquiv.ofBijective f (show Function.Bijective f.toLinearMap from he.symm ▸ g.bijective)⟩

private theorem coefficientAlgebra_enveloping_surjective [FiniteDimensional K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] (b₀ : Module.Basis I F D)
    (hb₀ : ∀ i, (b₀ i : A) = b i) :
    Function.Surjective (AlgHom.mulLeftRight F D) := by
  classical
  let : FiniteDimensional F D := Module.Finite.of_basis b₀
  let φ := (AlgHom.mulLeftRight F D).toLinearMap
  let ψ := (AlgHom.mulLeftRight K A).toLinearMap
  have hdim : Module.finrank F (D ⊗[F] Dᵐᵒᵖ) = Module.finrank F (Module.End F D) := by
    simp [Module.finrank_tensorProduct, Module.finrank_linearMap,
      (opLinearEquiv F : D ≃ₗ[F] Dᵐᵒᵖ).finrank_eq.symm]
  change Function.Surjective φ
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := F)
    (V := D ⊗[F] Dᵐᵒᵖ) (V₂ := Module.End F D) hdim (f := φ)).mp
  suffices hker : ∀ t, φ t = 0 → t = 0 by
    intro x y hxy
    exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, hxy, sub_self]))
  intro t ht
  let bD := b₀.tensorProduct (b₀.map (opLinearEquiv F))
  let bA := b.tensorProduct (b.map (opLinearEquiv K))
  let c := bD.repr t
  have hcomp (i : I × I) (j : I) : (↑(φ (bD i) (b₀ j)) : A) = ψ (bA i) (b j) := by
    change (↑(AlgHom.mulLeftRight F D (bD i) (b₀ j)) : A) =
      AlgHom.mulLeftRight K A (bA i) (b j)
    simp only [bD, bA, Module.Basis.tensorProduct_apply', Module.Basis.map_apply,
      AlgHom.mulLeftRight_apply, Subalgebra.coe_mul, hb₀]
    change b i.1 * b j * (↑(b₀ i.2) : A) = b i.1 * b j * b i.2
    rw [hb₀]
  have hkill : ψ (∑ i, (c i : K) • bA i) = 0 := by
    apply b.ext
    intro j
    have hj := congrArg (fun z : Module.End F D => (D).val (z (b₀ j))) ht
    change (D).val (φ t (b₀ j)) = 0 at hj
    rw [← bD.sum_repr t, map_sum φ, LinearMap.sum_apply, map_sum] at hj
    simp only [map_smul φ, LinearMap.smul_apply,
      Subalgebra.val_apply, coe_coefficient_smul, hcomp] at hj
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply] using hj
  have hzero : ∑ i, (c i : K) • bA i = 0 := by
    apply (envelopingEquiv K A).injective
    rw [map_zero, envelopingEquiv_apply]
    exact hkill
  have hc : c = 0 := by
    apply Finsupp.ext
    intro i
    apply Subtype.ext
    change (c i : K) = 0
    exact Fintype.linearIndependent_iff.mp bA.linearIndependent _ hzero i
  apply bD.repr.injective
  exact hc.trans bD.repr.map_zero.symm

end Coefficients

/-- A finite central simple algebra over an algebraic extension comes from a finite
intermediate field that can contain prescribed coefficients. -/
def FiniteStageStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (A : CSA.{u, u} K) (S : Finset K),
    ∃ F : IntermediateField k K, FiniteDimensional k F ∧ (∀ x ∈ S, x ∈ F) ∧
      ∃ B : CSA.{u, u} F, Nonempty (Langlands.Brauer.baseChange K B ≃ₐ[K] A)

/-- A finite central simple algebra over an algebraic extension descends to a finite
intermediate field containing any specified finite set of scalars. -/
theorem exists_finite_stage {k K : Type u} [Field k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] (A : CSA.{u, u} K) (S : Finset K) :
    ∃ F : IntermediateField k K, FiniteDimensional k F ∧ (∀ x ∈ S, x ∈ F) ∧
      ∃ B : CSA.{u, u} F, Nonempty (Langlands.Brauer.baseChange K B ≃ₐ[K] A) := by
  classical
  let I := Fin (Module.finrank K A)
  let b : Module.Basis I K A := Module.finBasis K A
  let T := (S : Set K) ∪ Set.range (fun i : I => b.repr 1 i) ∪
    Set.range (fun p : I × I × I => b.repr (b p.1 * b p.2.1) p.2.2)
  let F := IntermediateField.adjoin k T
  have hT : T.Finite := (S.finite_toSet.union (Set.finite_range _)).union (Set.finite_range _)
  let : Finite T := hT.to_subtype
  have hS : ∀ x ∈ S, x ∈ F := fun _ hx =>
    IntermediateField.subset_adjoin k T (Or.inl (Or.inl hx))
  have hOne (i : I) : b.repr 1 i ∈ F :=
    IntermediateField.subset_adjoin k T (Or.inl (Or.inr ⟨i, rfl⟩))
  have hMul (i j l : I) : b.repr (b i * b j) l ∈ F :=
    IntermediateField.subset_adjoin k T (Or.inr ⟨(i, j, l), rfl⟩)
  let D := coefficientAlgebra F b hOne hMul
  obtain ⟨b₀, hb₀⟩ := coefficientBasis_exists F b hOne hMul
  let : FiniteDimensional F D := Module.Finite.of_basis b₀
  have hs := coefficientAlgebra_enveloping_surjective F b hOne hMul b₀ hb₀
  let : IsSimpleRing D := isSimpleRing_of_enveloping_surjective F D hs
  let : Algebra.IsCentral F D := isCentral_of_enveloping_surjective F D hs
  let B : CSA.{u, u} F := { toAlgCat := AlgCat.of F D }
  exact ⟨F, inferInstance, hS, B, exists_baseChangeEquiv F b hOne hMul b₀ hb₀⟩

theorem finiteStage : FiniteStageStatement.{u} := by
  intro k K _ _ _ _ A S
  exact exists_finite_stage A S

end Langlands.CentralSimple
