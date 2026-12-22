import Langlands.Endoscopy.Weighted.DiagonalFibres
import Langlands.Endoscopy.Weighted.DiagonalScalar
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Geometry of the descended diagonal charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Polynomial
open scoped TensorProduct

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) (side : Bool)

/-- The descended affine coordinate on the target line. -/
def parameter : P.rationalPatch side := ⟨(P.chart side).t n, P.transport_t side⟩

@[simp] theorem parameter_val : (P.parameter side).val = (P.chart side).t n := rfl

@[simp] theorem rationalDeck_parameter (ξ : rootsOfUnity n K) :
    P.rationalDeck side ξ (P.parameter side) = P.parameter side :=
  Subtype.ext (P.scale_t side ξ)

/-- The projection to the affine line over the ground field. -/
def project : k[X] →ₐ[k] P.rationalPatch side := aeval (P.parameter side)

@[simp] theorem project_X : P.project side X = P.parameter side := aeval_X _

theorem project_comp :
    (P.rationalPatch side).val.comp (P.project side) =
      (((P.chart side).projection n).restrictScalars k).comp
        (mapAlgHom (Algebra.ofId k K)) := by
  apply Polynomial.algHom_ext
  simp [coe_mapAlgHom]

private theorem finite_first {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [IsNoetherianRing A] (f : A →+* B) (g : B →+* C)
    (hg : Function.Injective g) (h : (g.comp f).Finite) : f.Finite := by
  let _ := f.toAlgebra
  let _ := (g.comp f).toAlgebra
  let l : B →ₐ[A] C := { g with commutes' := fun _ => rfl }
  have : Module.Finite A C := h
  exact Module.Finite.of_injective l.toLinearMap hg

omit [Finite k] in
private theorem finite_coefficients :
    (Polynomial.mapRingHom (algebraMap k K)).Finite := by
  let e := (Algebra.TensorProduct.comm k k[X] K).trans (polyEquivTensor k K).symm
  have he : mapRingHom (algebraMap k K) =
      e.toRingEquiv.toRingHom.comp (algebraMap k[X] (k[X] ⊗[k] K)) := by
    apply RingHom.ext
    intro p
    change p.map (algebraMap k K) = (polyEquivTensor k K).symm (1 ⊗ₜ[k] p)
    rw [polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]
  rw [he]
  exact e.toRingEquiv.finite.comp (RingHom.finite_algebraMap.mpr inferInstance)

variable [NeZero n]

@[simp] theorem marked_parameter : P.marked side (P.parameter side) = 0 :=
  P.origin_t side

theorem finite_project : (P.project side).Finite := by
  apply finite_first _ (P.rationalPatch side).val.toRingHom Subtype.val_injective
  change ((P.rationalPatch side).val.comp (P.project side)).Finite
  rw [project_comp]
  exact RingHom.Finite.comp ((P.chart side).finite_projection n (NeZero.pos n))
    finite_coefficients

theorem injective_project : Function.Injective (P.project side) := by
  suffices Function.Injective ((P.rationalPatch side).val.comp (P.project side)) from
    fun _ _ h => this (congrArg (P.rationalPatch side).val h)
  rw [project_comp]
  exact ((P.chart side).injective_projection n (NeZero.pos n)).comp
    (Polynomial.map_injective _ (algebraMap k K).injective)

theorem smooth : Algebra.Smooth k (P.rationalPatch side) := by
  have : Algebra.Smooth K (P.Patch side) := (P.chart side).smooth n P.primitive.neZero'.out
  have : Algebra.Smooth K (K ⊗[k] P.rationalPatch side) :=
    Algebra.Smooth.of_equiv (P.splitEquiv side).symm
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K

/-- After extension to a field containing `K` the split equations describe the chart. -/
def splitOver (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] :
    L ⊗[k] P.rationalPatch side ≃ₐ[L] L ⊗[K] P.Patch side :=
  (Algebra.TensorProduct.cancelBaseChange k K L L (P.rationalPatch side)).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) (P.splitEquiv side))

theorem connected_over (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L] :
    ConnectedSpace (PrimeSpectrum (L ⊗[k] P.rationalPatch side)) := by
  let j : K →ₐ[k] L := IsAlgClosed.lift
  let _ := j.toRingHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  have hc : ConnectedSpace (PrimeSpectrum (L ⊗[K] P.Patch side)) :=
    (P.chart side).connected_tensor n L (NeZero.pos n) (P.slope_ne side)
  let e := PrimeSpectrum.homeomorphOfRingEquiv (R := L ⊗[K] P.Patch side)
    (S := L ⊗[k] P.rationalPatch side) (P.splitOver side L).symm.toRingEquiv
  exact { toPreconnectedSpace := e.surjective.denseRange.preconnectedSpace e.continuous
          toNonempty := hc.toNonempty.map e }

end Langlands.Endoscopy.Weighted.DiagonalPencil
