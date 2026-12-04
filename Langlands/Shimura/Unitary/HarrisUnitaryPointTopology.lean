import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.Shimura.Unitary.SimilitudePointTopology
import Langlands.Shimura.Unitary.HarrisUnitaryWeilRestriction

/-! # The topology of the scalar-extended unitary scheme points -/

noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

universe u

variable {k A S : Type u} [CommRing k] [Ring A] [Algebra k A]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ k A) (σ : AlgebraInvolution k A)
  [CommRing S] [Algebra k S] [TopologicalSpace S] [IsTopologicalRing S]

/-- Over a topological coefficient algebra `S`, the affine comparison identifies the
canonical point topology of the unitary group scheme with the subspace topology of the
unitary elements of `S ⊗[k] A` inside the units, where `S ⊗[k] A` carries its
`S`-module topology. -/
def unitaryAffinePointsContinuousEquiv :
    letI : TopologicalSpace (S ⊗[k] A) := moduleTopology S (S ⊗[k] A)
    letI : TopologicalSpace
        ((unitaryGroupScheme b σ).affinePoints (CommAlgCat.of (CommRingCat.of k) S)) :=
      (unitaryGroupScheme b σ).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of k) S)
    (unitaryGroupScheme b σ).affinePoints (CommAlgCat.of (CommRingCat.of k) S) ≃ₜ*
      (σ.baseChange S).unitary := by
  letI : TopologicalSpace (S ⊗[k] A) := moduleTopology S (S ⊗[k] A)
  letI : TopologicalSpace
      ((unitaryGroupScheme b σ).affinePoints (CommAlgCat.of (CommRingCat.of k) S)) :=
    (unitaryGroupScheme b σ).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of k) S)
  letI : TopologicalSpace
      ((groupScheme b σ).affinePoints (CommAlgCat.of (CommRingCat.of k) S)) :=
    (groupScheme b σ).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of k) S)
  let u := unitaryAffinePointsEquiv b σ (CommAlgCat.of (CommRingCat.of k) S)
  let h := affinePointsHomeomorph (S := S) b σ
  let t := (unitaryGroupScheme b σ).affinePointsTarget (unitaryInclusion b σ)
    (CommAlgCat.of (CommRingCat.of k) S)
  have hinc (x : (unitaryGroupScheme b σ).affinePoints (CommAlgCat.of (CommRingCat.of k) S)) :
      (σ.baseChange S).unitaryInclusion (u x) = h (t x) :=
    unitaryAffinePointsEquiv_inclusion b σ (CommAlgCat.of (CommRingCat.of k) S) x
  have hht : Continuous fun x => h (t x) :=
    h.continuous.comp ((unitaryGroupScheme b σ).continuous_affinePointsTarget
      (CommAlgCat.of (CommRingCat.of k) S) (unitaryInclusion b σ))
  have hval : Continuous fun x => ((σ.baseChange S).unitaryInclusion (u x)).val.1 :=
    (continuous_fst.comp (continuous_subtype_val.comp hht)).congr fun x => by
      change (h (t x)).val.1 = ((σ.baseChange S).unitaryInclusion (u x)).val.1
      rw [hinc]
  have hI := isEmbedding_affinePointsTarget (unitaryGroupScheme b σ) (groupScheme b σ)
    (CommAlgCat.of (CommRingCat.of k) S) (unitaryInclusion b σ)
  have hU : Continuous ((σ.baseChange S).unitaryInclusion :
      (σ.baseChange S).unitary → (σ.baseChange S).similitudes) :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  exact
    { toMulEquiv := u
      continuous_toFun := hval.subtype_mk fun x => (u x).2
      continuous_invFun := by
        apply hI.continuous_iff.mpr
        refine (h.symm.continuous.comp hU).congr fun x => ?_
        change h.symm ((σ.baseChange S).unitaryInclusion x) = t (u.symm x)
        rw [← u.apply_symm_apply x, hinc, u.symm_apply_apply,
          ContinuousMulEquiv.symm_apply_apply] }

@[simp]
theorem unitaryAffinePointsContinuousEquiv_apply
    (x : (unitaryGroupScheme b σ).affinePoints (CommAlgCat.of (CommRingCat.of k) S)) :
    unitaryAffinePointsContinuousEquiv b σ x =
      unitaryAffinePointsEquiv b σ (CommAlgCat.of (CommRingCat.of k) S) x := rfl

end Langlands.Shimura.AlgebraInvolution.SchemeModel
