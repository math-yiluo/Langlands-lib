import Langlands.BaseChange.Unitary.IntegralBlockOrbitMatrix
import Langlands.Shimura.Unitary.SimilitudePointTopology
import Langlands.GroupScheme.AffineWeilTensorPointTopology

/-! # Continuity of restricted matrix coordinates -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u

namespace Langlands.BaseChange.Unitary

open Shimura MatrixPattern GroupScheme

namespace AdjointPattern

variable {W : Type u} [Fintype W] [DecidableEq W] {bar : W → W} {n : ℕ}
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)]
  [∀ w, Algebra R (E w)] (p : AdjointPattern bar n)
  (c : ∀ w, E (bar w) →ₐ[R] E w)
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  {κ : W → Type u} [∀ w, Fintype (κ w)] (b : ∀ w, Module.Basis (κ w) R (E w))
  (S : Type u) [CommRing S] [Algebra R S]

/-- Read one entry of the scalar-extended support algebra as a linear map. -/
def tensorEntry (w : W) (i j : Fin n) : S ⊗[R] p.algebra R E →ₗ[S] S ⊗[R] E w where
  toFun x := (piBaseChangeEquiv R E p.rel p.refl p.trans S x).val w i j
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

variable [TopologicalSpace S] [IsTopologicalRing S]

local instance affineTopology :
    TopologicalSpace ((p.group c hc b).affinePoints (CommAlgCat.of (CommRingCat.of R) S)) :=
  (p.group c hc b).affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of R) S)

theorem continuous_affine_entry (w : W) (i j : Fin n) :
    let _ := moduleTopology S (S ⊗[R] E w)
    Continuous (fun x => (p.affineMatrixPoints c hc b (CommAlgCat.of (CommRingCat.of R) S) x).val.1.val.val w i j) := by
  let _ := moduleTopology S (S ⊗[R] E w)
  let _ := moduleTopology S (S ⊗[R] p.algebra R E)
  let _ := IsModuleTopology.toContinuousAdd S (S ⊗[R] E w)
  have he := (AlgebraInvolution.SchemeModel.affinePointsHomeomorph (S := S)
    (p.entryBasis b) (p.adjoint c hc)).continuous
  exact (IsModuleTopology.continuous_of_linearMap (p.tensorEntry (E := E) S w i j)).comp
    (Units.continuous_val.comp (continuous_fst.comp (continuous_subtype_val.comp he)))

theorem continuous_affine_multiplier :
    Continuous (fun x => ((p.affineMatrixPoints c hc b (CommAlgCat.of (CommRingCat.of R) S) x).val.2 : Sˣ)) := by
  let _ := moduleTopology S (S ⊗[R] p.algebra R E)
  have he := (AlgebraInvolution.SchemeModel.affinePointsHomeomorph (S := S)
    (p.entryBasis b) (p.adjoint c hc)).continuous
  have hm : Continuous (fun x : (p.adjoint c hc).Points S => x.val.2) :=
    continuous_snd.comp continuous_subtype_val
  exact hm.comp he

end AdjointPattern

namespace IntegralBlockOrbit

variable {A : Type u} [CommRing A] {n : ℕ} (D : IntegralBlockOrbit A n)
  (k : Type u) [CommRing k] [Algebra A k] [TopologicalSpace k]
  [TopologicalSpace (D.R ⊗[A] k)] [IsTopologicalRing (D.R ⊗[A] k)]
  (h : ∀ r : D.R, Continuous (fun t : k => r ⊗ₜ[A] t))

local instance ambientTopology : TopologicalSpace (Over.mk (Spec.algebraMap A k) ⟶ D.ambient.X) :=
  D.ambient.affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of A) k)

local instance blockTopology : TopologicalSpace (D.blockGroup.affinePoints (D.scalarTest k)) :=
  D.blockGroup.affinePointsTopologicalSpace (D.scalarTest k)

include h in
theorem continuous_entry (w : D.W) (i j : Fin n) :
    let _ := moduleTopology (D.R ⊗[A] k) ((D.R ⊗[A] k) ⊗[D.R] D.E w)
    Continuous (fun x => (D.matrixEquiv k x).val.1.val.val w i j) := by
  let _ := moduleTopology (D.R ⊗[A] k) ((D.R ⊗[A] k) ⊗[D.R] D.E w)
  exact ((AdjointPattern.blocks D.shape D.reverse).continuous_affine_entry D.c D.involutive
    D.basis (D.R ⊗[A] k) w i j).comp (AffineWeil.continuous_tensorPointsEquiv A D.R k D.blockGroup h)

include h in
theorem continuous_multiplier : Continuous (fun x => (D.matrixEquiv k x).val.2) := by
  exact ((AdjointPattern.blocks D.shape D.reverse).continuous_affine_multiplier D.c D.involutive
    D.basis (D.R ⊗[A] k)).comp (AffineWeil.continuous_tensorPointsEquiv A D.R k D.blockGroup h)

end IntegralBlockOrbit

end Langlands.BaseChange.Unitary
