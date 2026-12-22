import Langlands.Endoscopy.Weighted.DiagonalConnected
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Scalar extension of a diagonal chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalChart
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency.types false

universe u v w
variable {K : Type u} [Field K] {ι : Type v} (D : DiagonalChart K ι) (n : ℕ)
    (L : Type w) [Field L] [Algebra K L]

/-- Apply the field embedding to both rows of coefficients. -/
def extend : DiagonalChart L ι where
  a i := algebraMap K L (D.a i)
  b i := algebraMap K L (D.b i)
  ne i := (map_ne_zero_iff _ (algebraMap K L).injective).mpr (D.ne i)
  separate i j hij := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr (D.separate hij)

/-- Carry the parameter and root variables to the extended chart. -/
def scalarMap : D.Coord n →ₐ[K] (D.extend L).Coord n :=
  D.lift n ((D.extend L).t n) ((D.extend L).z n) (by
    intro i
    rw [z_pow, rhs, rhs, IsScalarTower.algebraMap_apply K L _ (D.a i),
      IsScalarTower.algebraMap_apply K L _ (D.b i)]
    rfl)

@[simp] theorem scalarMap_t : D.scalarMap n L (D.t n) = (D.extend L).t n := by
  rw [scalarMap, lift_t]

@[simp] theorem scalarMap_z (i : ι) : D.scalarMap n L (D.z n i) = (D.extend L).z n i := by
  rw [scalarMap, lift_z]

private def liftExtension {A : Type*} [CommRing A] [Algebra K A] [Algebra L A]
    [IsScalarTower K L A] (j : D.Coord n →ₐ[K] A) : (D.extend L).Coord n →ₐ[L] A :=
  (D.extend L).lift n (j (D.t n)) (fun i => j (D.z n i)) (by
    intro i
    rw [← map_pow, z_pow, rhs, map_add, map_mul, map_pow, AlgHom.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K L _ (D.a i), IsScalarTower.algebraMap_apply K L _ (D.b i)]
    rfl)

private def fromExtension : (D.extend L).Coord n →ₐ[L] L ⊗[K] D.Coord n :=
  D.liftExtension n L (A := L ⊗[K] D.Coord n) Algebra.TensorProduct.includeRight

private theorem fromExtension_t : D.fromExtension n L ((D.extend L).t n) = 1 ⊗ₜ[K] D.t n := by
  exact (D.extend L).lift_t n _ _ _

private theorem fromExtension_z (i : ι) :
    D.fromExtension n L ((D.extend L).z n i) = 1 ⊗ₜ[K] D.z n i := by
  exact (D.extend L).lift_z n _ _ _ i

/-- The tensor product is presented by the same equations over `L`. -/
def baseChangeEquiv : L ⊗[K] D.Coord n ≃ₐ[L] (D.extend L).Coord n :=
  AlgEquiv.ofAlgHom (AlgHom.liftEquiv K L _ _ (D.scalarMap n L)) (D.fromExtension n L) (by
    apply (D.extend L).hom_ext n
    · simp [fromExtension_t]
    · intro i
      simp [fromExtension_z]) (by
    apply Algebra.TensorProduct.ext_ring
    refine D.hom_ext n (B := L ⊗[K] D.Coord n) ?_ ?_
    · simp [fromExtension_t]
    · intro i
      simp [fromExtension_z])

@[simp] theorem baseChangeEquiv_tmul (x : L) (a : D.Coord n) :
    D.baseChangeEquiv n L (x ⊗ₜ[K] a) = x • D.scalarMap n L a := rfl

/-- The chart remains connected over every extension of the ground field. -/
theorem connected_tensor [Finite ι] (hn : 0 < n) (hb : ∀ i, D.b i ≠ 0) :
    ConnectedSpace (PrimeSpectrum (L ⊗[K] D.Coord n)) := by
  have := (D.extend L).connected n hn (fun i =>
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr (hb i))
  let e := PrimeSpectrum.homeomorphOfRingEquiv (S := L ⊗[K] D.Coord n)
    (D.baseChangeEquiv n L).symm.toRingEquiv
  exact { toPreconnectedSpace := e.surjective.denseRange.preconnectedSpace e.continuous
          toNonempty := ⟨e (Classical.arbitrary _)⟩ }

end Langlands.Endoscopy.Weighted.DiagonalChart
