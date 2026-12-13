import Langlands.Algebra.FiniteBialgebraHom
import Langlands.Geometry.FormalGroup.DieudonneCovectorPrimitives

/-! # Primitive covectors under extension of the coefficient field -/

noncomputable section

open scoped TensorProduct

namespace Langlands.DieudonneCovectors

open WittCovector FiniteBialgebraHom

universe u

variable (p : ℕ) [Fact p.Prime] (k K : Type u) [Field k] [Field K]
  [CharP k p] [PerfectRing k p] [CharP K p] [PerfectRing K p] [Algebra k K]
  (A : Type u) [CommRing A] [Bialgebra k A] [CharP A p]

private local instance tensorCharP : CharP (K ⊗[k] A) p :=
  bialgebraCharP p K _

private local instance squareCharP : CharP (A ⊗[k] A) p :=
  bialgebraCharP p k _

omit [CharP A p] in
/-- Test primitivity after field extension using just the scalar extensions of the
three original algebra maps. -/
theorem mem_primitives_tensor_iff {x : Full p (K ⊗[k] A)} :
    x ∈ primitives p K (K ⊗[k] A) ↔
    Full.map (Algebra.TensorProduct.map (AlgHom.id k K) (Bialgebra.comulAlgHom k A)) x =
      Full.map (inclFirst k) x + Full.map (inclSecond k) x := by
  rw [mem_primitives_iff, ← (Full.map_injective (p := p) (tensorSquareEquiv k A K).toAlgHom
    (tensorSquareEquiv k A K).injective).eq_iff, map_add]
  apply iff_of_eq
  apply congrArg₂ Eq
  · exact Full.ext fun i => tensorSquareEquiv_comul k (x.coeff i)
  apply congrArg₂ (· + ·)
  · apply Full.ext
    intro i
    change tensorSquareEquiv k A K (x.coeff i ⊗ₜ[K] 1) = inclFirst k (x.coeff i)
    rw [tensorSquareEquiv_tmul, map_one, mul_one]
  · apply Full.ext
    intro i
    change tensorSquareEquiv k A K (1 ⊗ₜ[K] x.coeff i) = inclSecond k (x.coeff i)
    rw [tensorSquareEquiv_tmul, map_one, one_mul]

private theorem map_inverseFrobeniusIter (a : WittVector p k) (n : ℕ) :
    WittVector.map (algebraMap k K) (inverseFrobeniusIter p k n a) =
      inverseFrobeniusIter p K n (WittVector.map (algebraMap k K) a) := by
  let f : WittVector p k →+* WittVector p K := WittVector.map (algebraMap k K)
  have hf (b : WittVector p k) :
      WittVector.frobeniusEquiv p K (f b) = f (WittVector.frobeniusEquiv p k b) := by
    apply WittVector.ext
    intro i
    simp only [f, WittVector.frobeniusEquiv_apply, WittVector.map_coeff,
      WittVector.coeff_frobenius_charP, map_pow]
  induction n with
  | zero => rfl
  | succ n ih =>
    change f ((WittVector.frobeniusEquiv p k).symm (inverseFrobeniusIter p k n a)) =
      (WittVector.frobeniusEquiv p K).symm (inverseFrobeniusIter p K n (f a))
    apply (WittVector.frobeniusEquiv p K).injective
    rw [hf, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact ih

/-- The two Witt scalar actions agree along the map induced by the field extension. -/
theorem full_smul_scalarTower {R : Type u} [CommRing R] [CharP R p]
    [Algebra k R] [Algebra K R] [IsScalarTower k K R]
    (a : WittVector p k) (x : Full p R) :
    a • x = WittVector.map (algebraMap k K) a • x := by
  apply Full.ext
  intro i
  obtain ⟨n, hn, hn'⟩ := ((Full.eventually_smulWindow a x i).and
    (Full.eventually_smulWindow (WittVector.map (algebraMap k K) a) x i)).exists
  rw [Full.smul_def, Full.smul_def, ← hn, ← hn']
  have h : WittVector.map (algebraMap k R) (inverseFrobeniusIter p k n a) =
      WittVector.map (algebraMap K R)
        (inverseFrobeniusIter p K n (WittVector.map (algebraMap k K) a)) := by
    rw [← map_inverseFrobeniusIter]
    apply WittVector.ext
    intro j
    simp only [WittVector.map_coeff, IsScalarTower.algebraMap_apply k K R]
  exact congrArg (fun z => (window p n x.coeff * z).coeff (n - i)) h

local notation "ι" => (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)

private theorem includeRight_mem (x : primitives p k A) :
    Full.map ι x.val ∈ primitives p K (K ⊗[k] A) := by
  rw [mem_primitives_tensor_iff]
  let g : (A ⊗[k] A) →ₐ[k] K ⊗[k] (A ⊗[k] A) := Algebra.TensorProduct.includeRight
  have h := congrArg (Full.map g) ((mem_primitives_iff p k A).mp x.property)
  rw [map_add] at h
  have hmap (f : A →ₐ[k] A ⊗[k] A) :
      Full.map (Algebra.TensorProduct.map (AlgHom.id k K) f) (Full.map ι x.val) =
        Full.map g (Full.map f x.val) := by
    apply Full.ext
    intro i
    simp only [Full.map_coeff, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, g]
  rw [hmap, inclFirst, inclSecond, hmap, hmap]
  exact h

/-- Extend primitive covectors semilinearly by applying `a ↦ 1 ⊗ a` to the entries. -/
def primitiveTensorMap : primitives p k A →ₛₗ[WittVector.map (p := p) (algebraMap k K)]
    primitives p K (K ⊗[k] A) where
  toFun x := ⟨Full.map ι x.val, includeRight_mem p k K A x⟩
  map_add' x y := Subtype.ext (map_add (Full.map ι) x.val y.val)
  map_smul' a x := Subtype.ext ((map_smul (Full.map ι) a x.val).trans
    (full_smul_scalarTower p k K a _))

theorem primitiveTensorMap_coeff (x : primitives p k A) (i : ℕ) :
    (primitiveTensorMap p k K A x).val.coeff i = (1 : K) ⊗ₜ[k] x.val.coeff i := rfl

end Langlands.DieudonneCovectors
