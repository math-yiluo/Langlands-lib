import Langlands.BaseChange.Unitary.IntegralBlockOrbitMatrix
import Langlands.Shimura.Unitary.SimilitudeLift

/-! # Integral sections in matrix coordinates -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u

namespace Langlands.BaseChange.Unitary

open Shimura MatrixPattern GroupScheme

namespace AdjointPattern

variable {W : Type u} [Fintype W] [DecidableEq W] {bar : W → W} {n : ℕ}
  {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  (p : AdjointPattern bar n)
  (c : ∀ w, E (bar w) →ₐ[R] E w)
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  {κ : W → Type u} [∀ w, Fintype (κ w)] (b : ∀ w, Module.Basis (κ w) R (E w))
  (hi : Function.Injective (algebraMap R S))

/-- Lift the entries to the original coefficient rings, reflecting the support condition. -/
def liftEntries (x : p.algebra S (fun w => S ⊗[R] E w))
    (h : ∀ w i j, ∃ a : E w, (1 : S) ⊗ₜ[R] a = x.val w i j) : p.algebra R E := by
  refine ⟨fun w i j => (h w i j).choose, ?_⟩
  apply (mem_piSubalgebra R E p.rel p.refl p.trans _).mpr
  intro w i j hij
  let _ : Module.Free R (E w) := Module.Free.of_basis (b w)
  apply Algebra.TensorProduct.includeRight_injective (B := E w) hi
  rw [map_zero]
  exact (h w i j).choose_spec.trans
    ((mem_piSubalgebra S (fun v => S ⊗[R] E v) p.rel p.refl p.trans _).mp x.property w i j hij)

omit [∀ w, Fintype (κ w)] in
include hi b in
theorem lift_iff (z : S ⊗[R] p.algebra R E) :
    (∃ x : R ⊗[R] p.algebra R E, AlgebraInvolution.changeCoefficients (Algebra.ofId R S) x = z) ↔
    ∀ w i j, ∃ a : E w, (1 : S) ⊗ₜ[R] a =
      (piBaseChangeEquiv R E p.rel p.refl p.trans S z).val w i j := by
  constructor
  · rintro ⟨x,rfl⟩ w i j
    obtain ⟨m,rfl⟩ := (Algebra.TensorProduct.lid R (p.algebra R E)).symm.surjective x
    refine ⟨m.val w i j, ?_⟩
    rw [Algebra.TensorProduct.lid_symm_apply, AlgebraInvolution.changeCoefficients_tmul,
      map_one, piBaseChangeEquiv_tmul_apply]
  · intro h
    let m := p.liftEntries b hi (piBaseChangeEquiv R E p.rel p.refl p.trans S z) h
    refine ⟨1 ⊗ₜ[R] m, ?_⟩
    rw [AlgebraInvolution.changeCoefficients_tmul, map_one]
    apply (piBaseChangeEquiv R E p.rel p.refl p.trans S).injective
    apply Subtype.ext
    funext w
    apply Matrix.ext
    intro i j
    rw [piBaseChangeEquiv_tmul_apply]
    exact (h w i j).choose_spec

private theorem flatOfBasis {M J : Type u} [AddCommGroup M] [Module R M]
    (d : Module.Basis J R M) : Module.Flat R M := by
  let _ := Module.Free.of_basis d
  infer_instance

include hi in
set_option maxHeartbeats 800000 in
theorem affine_extends_iff (x : (p.group c hc b).affinePoints (CommAlgCat.of (CommRingCat.of R) S)) :
    ExtendsToSection (G := p.group c hc b) x ↔
    (∀ w i j, ∃ a : E w, (1 : S) ⊗ₜ[R] a = (p.affineMatrixPoints c hc b _ x).val.1.val.val w i j) ∧
      ∃ t : Rˣ, algebraMap R S t.val = (p.affineMatrixPoints c hc b _ x).val.2.val := by
  let _ : Module.Flat R (p.algebra R E) := flatOfBasis (p.entryBasis b)
  let e := AlgebraInvolution.SchemeModel.affinePointsEquiv (p.entryBasis b) (p.adjoint c hc)
  let f := CommAlgCat.ofHom (Algebra.ofId R S)
  rw [extendsToSection_iff]
  refine Iff.trans (b := e _ x ∈ ((p.adjoint c hc).baseChangeMap f).range) ?_ ?_
  · constructor
    · rintro ⟨y,rfl⟩
      exact ⟨e _ y, (AlgebraInvolution.SchemeModel.affinePointsEquiv_naturality _ _ f y).symm⟩
    · rintro ⟨g,hg⟩
      obtain ⟨y,rfl⟩ := (e _).surjective g
      refine ⟨y, (e _).injective ?_⟩
      exact (AlgebraInvolution.SchemeModel.affinePointsEquiv_naturality _ _ f y).trans hg
  · rw [AlgebraInvolution.mem_range_baseChangeMap_iff _ hi, p.lift_iff b hi]
    rfl

end AdjointPattern

namespace IntegralBlockOrbit

variable {A : Type u} [CommRing A] {n : ℕ} (D : IntegralBlockOrbit A n)
  (k : Type u) [CommRing k] [Algebra A k]

set_option maxHeartbeats 800000 in
theorem extends_entries (hi : Function.Injective (algebraMap A k))
    (x : Over.mk (Spec.algebraMap A k) ⟶ D.ambient.X) :
    ExtendsToSection (G := D.ambient) x ↔
    (∀ w i j, ∃ a : D.E w, (1 : D.R ⊗[A] k) ⊗ₜ[D.R] a =
        (D.matrixEquiv k x).val.1.val.val w i j) ∧
      ∃ t : D.Rˣ, algebraMap D.R (D.R ⊗[A] k) t.val = (D.matrixEquiv k x).val.2.val := by
  have hj : Function.Injective (algebraMap D.R (D.R ⊗[A] k)) :=
    Algebra.TensorProduct.includeLeft_injective (S := A) (A := D.R) hi
  exact (D.extends_iff k x).trans ((AdjointPattern.blocks D.shape D.reverse).affine_extends_iff
    D.c D.involutive D.basis hj (D.points k x))

end IntegralBlockOrbit

end Langlands.BaseChange.Unitary
