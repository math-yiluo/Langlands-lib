import Langlands.AbelianScheme.CMType.Lattice
import Langlands.AbelianScheme.CMType.GoodReduction
import Langlands.AbelianScheme.ComplexRiemannProof
import Langlands.AlgebraicGeometry.Modules.DerivedSections
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Complex realization of a CM type -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry Polynomial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.AbelianScheme.CM

variable {L : Type} [Field L] [NumberField L] [IsCMField L] (Φ : Global.CMType L)

/-- The order acting by multiplication in the diagonal embedding. -/
def diagonalAction : 𝓞 L →+* Module.End ℂ (Fin (degree Φ) → ℂ) :=
  (Algebra.lmul ℂ (Fin (degree Φ) → ℂ)).toRingHom.comp (diagonal Φ)

theorem diagonalAction_charpoly (x : 𝓞 L) :
    (diagonalAction Φ x).charpoly = ∏ σ : {σ : L →+* ℂ // σ ∈ Φ}, (X - C (σ.val x)) := by
  have h : diagonalAction Φ x = (Matrix.diagonal (diagonal Φ x)).toLin' := by
    apply LinearMap.ext
    intro v
    funext i
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    rfl
  rw [h, Matrix.charpoly_toLin', Matrix.charpoly_diagonal]
  exact Fintype.prod_equiv (index Φ) _ _ (fun _ => rfl)

variable (u : ComplexExponentialSystem) (A : AbelianScheme ComplexBase)

/-- Lie representation in the exponential coordinates. -/
def differential : End A →+* Module.End ℂ (Fin (u.obj A).dimension → ℂ) :=
  (u.obj A).coordinates.symm.conjRingEquiv.toRingHom.comp
    { toFun := fun f : End A => (complexLieFunctor.map f.asHom).hom
      map_zero' := by
        change (moduleSpecΓFunctor.map (lieMap (0 : A ⟶ A))).hom = _
        rw [lieMap_zero]
        rfl
      map_one' := by change (complexLieFunctor.map (𝟙 A)).hom = _; rw [complexLieFunctor.map_id]; rfl
      map_add' := by
        intro f g
        change (moduleSpecΓFunctor.map (lieMap (f.asHom + g.asHom))).hom = _
        rw [lieMap_add]
        rfl
      map_mul' := by
        intro f g
        change (complexLieFunctor.map (g.asHom ≫ f.asHom)).hom = _
        rw [Functor.map_comp]
        rfl }

theorem differential_injective : Function.Injective (differential u A) := by
  intro f g h
  exact End.ext (u.eq_of_coordinateDifferential_eq (g := f.asHom) (g' := g.asHom) h)

private theorem realize (e : (Fin (degree Φ) → ℂ) ≃ₗ[ℂ] (Fin (u.obj A).dimension → ℂ))
    (he : (lattice Φ).map (e.toLinearMap.restrictScalars ℤ) = (u.obj A).periodLattice) :
    ∃ a : 𝓞 L →+* End A, ∀ x, differential u A (a x) = e.conj (diagonalAction Φ x) := by
  apply liftAction (differential u A) (differential_injective u A)
    (e.conjRingEquiv.toRingHom.comp (diagonalAction Φ))
  intro x
  suffices h : ∀ z ∈ (u.obj A).periodLattice,
      e.conj (diagonalAction Φ x) z ∈ (u.obj A).periodLattice by
    obtain ⟨f, hf, _⟩ := complexRiemann.2 u A A _ h
    exact ⟨End.of f, hf⟩
  rw [← he]
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  refine ⟨diagonal Φ (x * y), ⟨x * y, rfl⟩, ?_⟩
  change e (diagonal Φ (x * y)) = e (diagonalAction Φ x (e.symm (e (diagonal Φ y))))
  rw [e.symm_apply_apply, map_mul]
  rfl

/-- The Lie polynomial of the integral action realizes the given CM type. -/
theorem complexModel :
    ∃ (B : AbelianScheme ComplexBase) (a : 𝓞 L →+* End B) (_ : Module.Finite ℂ (ComplexLie B)),
      B.HasRelativeDimension (degree Φ) ∧ ∀ x,
        (complexLieFunctor.map (a x).asHom).hom.charpoly =
          ∏ σ : {σ : L →+* ℂ // σ ∈ Φ}, (X - C (σ.val x)) := by
  let s := ComplexHomAlgebraicity.system
  obtain ⟨B, e, he⟩ := complexRiemann.1 s _ (lattice Φ) (riemann Φ).some
  obtain ⟨a, ha⟩ := realize Φ s B e he
  let E := e.trans (s.obj B).coordinates
  let : Module.Finite ℂ (ComplexLie B) := Module.Finite.equiv E
  refine ⟨B, a, inferInstance, ?_, fun x => ?_⟩
  · have hd := (E.trans (analyticExponential B).coordinates.symm).finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hd
    rw [hd]
    exact analyticExponential_dimension B
  · have h := LinearEquiv.charpoly_conj (s.obj B).coordinates.symm
      (complexLieFunctor.map (a x).asHom).hom
    change (differential s B (a x)).charpoly = _ at h
    rw [ha x, LinearEquiv.charpoly_conj, diagonalAction_charpoly] at h
    exact h.symm

end Langlands.AbelianScheme.CM
