import Langlands.GroupScheme.FiniteAlgebraUnits
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Torus.UnipotentQuotientClosed
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Idempotents

/-! # Split tori from complete orthogonal idempotents in a finite algebra -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.FiniteAlgebraUnits

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  {I : Type u} [Fintype I] {e : I → A} (he : CompleteOrthogonalIdempotents e)

section Coefficients

variable (R : Type u) [CommRing R] [Algebra k R]

/-- The diagonal map of coefficient rings determined by the idempotents. -/
private def diagonalRingHom : (I → R) →+* R ⊗[k] A where
  toFun x := ∑ i, x i ⊗ₜ[k] e i
  map_zero' := by simp
  map_one' := by simp [← TensorProduct.tmul_sum, he.complete, Algebra.TensorProduct.one_def]
  map_add' x y := by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_mul' x y := by
    classical
    change ∑ i, (x i * y i) ⊗ₜ[k] e i =
      (∑ i, x i ⊗ₜ[k] e i) * ∑ j, y j ⊗ₜ[k] e j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, (he.idem i).eq]
    · intro j _ hj
      simp [Algebra.TensorProduct.tmul_mul_tmul, he.ortho hj.symm]
    · simp

private theorem diagonalRingHom_injective (hne : ∀ i, e i ≠ 0) :
    Function.Injective (diagonalRingHom (k := k) he R) := by
  classical
  intro x y h
  funext j
  have isolate (z : I → R) : diagonalRingHom he R z * (1 ⊗ₜ[k] e j) = z j ⊗ₜ[k] e j := by
    change (∑ i, z i ⊗ₜ[k] e i) * (1 ⊗ₜ[k] e j) = _
    rw [Finset.sum_mul, Finset.sum_eq_single j]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, (he.idem j).eq]
    · intro i _ hi
      simp [Algebra.TensorProduct.tmul_mul_tmul, he.ortho hi]
    · simp
  have ht : x j ⊗ₜ[k] e j = y j ⊗ₜ[k] e j := by rw [← isolate x, ← isolate y, h]
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k (hne j)
  simpa [hf] using congrArg
    (fun z => TensorProduct.rid k R (TensorProduct.map LinearMap.id f z)) ht

private def diagonalUnits : (I → Rˣ) →* (R ⊗[k] A)ˣ :=
  (Units.map (diagonalRingHom he R).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

private theorem diagonalUnits_injective (hne : ∀ i, e i ≠ 0) :
    Function.Injective (diagonalUnits (k := k) he R) := by
  intro x y h
  apply MulEquiv.piUnits.symm.injective
  apply Units.ext
  exact diagonalRingHom_injective (k := k) he R hne (congrArg Units.val h)

private theorem diagonalUnits_map {S : Type u} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (x : I → Rˣ) :
    Units.map (Algebra.TensorProduct.map f (AlgHom.id k A)).toMonoidHom (diagonalUnits he R x) =
      diagonalUnits he S (fun i => Units.map f.toMonoidHom (x i)) := by
  apply Units.ext
  change (Algebra.TensorProduct.map f (AlgHom.id k A)) (∑ i, (x i : R) ⊗ₜ[k] e i) =
    ∑ i, f (x i : R) ⊗ₜ[k] e i
  simp

end Coefficients

section Scheme

variable {d : ℕ} (b : Module.Basis (Fin d) k A)

local notation "F" => CommRingCat.of k
local notation "Torus" => splitTorus (Spec F) I

private def diagonalPoints (T : Over (Spec F)) : (T ⟶ (Torus).X) →* (T ⟶ (groupScheme b).X) :=
  (pointsEquiv b T).symm.toMonoidHom.comp
    ((diagonalUnits he ((algΓ F).obj T).unop).comp (splitTorus.pointsEquiv I T).toMonoidHom)

private theorem diagonalPoints_equiv {T : Over (Spec F)} (x : T ⟶ (Torus).X) :
    pointsEquiv b T (diagonalPoints he b T x) =
      diagonalUnits he ((algΓ F).obj T).unop (splitTorus.pointsEquiv I T x) :=
  (pointsEquiv b T).apply_symm_apply _

private theorem diagonalPoints_naturality {T T' : Over (Spec F)} (a : T' ⟶ T)
    (x : T ⟶ (Torus).X) :
    diagonalPoints he b T' (a ≫ x) = a ≫ diagonalPoints he b T x := by
  apply (pointsEquiv b T').injective
  rw [pointsEquiv_naturality, diagonalPoints_equiv, diagonalPoints_equiv,
    splitTorus.pointsEquiv_naturality]
  exact (diagonalUnits_map he _ (((algΓ F).map a).unop.hom) _).symm

/-- The split torus scaling a complete family of orthogonal idempotents independently. -/
def idempotentSplitTorusHom : Torus ⟶ groupScheme b :=
  homOfPoints (diagonalPoints he b) (diagonalPoints_naturality he b)

/-- If every idempotent is nonzero, the diagonal split torus is a closed subgroup. -/
theorem isClosedSubgroup_idempotentSplitTorusHom (hne : ∀ i, e i ≠ 0) :
    IsClosedSubgroup (idempotentSplitTorusHom he b) := by
  have : Mono (idempotentSplitTorusHom he b).hom.hom := by
    constructor
    intro Z x y h
    apply (splitTorus.pointsEquiv I Z).injective
    have h' := congrArg (pointsEquiv b Z) h
    simp only [idempotentSplitTorusHom, comp_homOfPoints, diagonalPoints_equiv] at h'
    exact diagonalUnits_injective (k := k) he ((algΓ F).obj Z).unop hne h'
  have := isAffineHom_splitTorus (Spec F) I
  exact IsTorus.isClosedSubgroup_of_mono (isSplitTorus_splitTorus _).isTorus _

end Scheme

end Langlands.GroupScheme.FiniteAlgebraUnits
