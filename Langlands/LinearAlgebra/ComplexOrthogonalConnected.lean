import Langlands.LinearAlgebra.ComplexOrthogonalConnectedStatement
import Mathlib.Data.List.Induction
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Matrix

/-! # The identity component of a complex orthogonal group -/

noncomputable section

universe u

namespace Langlands.QuadraticForm

open QuadraticMap

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (Q : QuadraticForm ℂ V)

/-- Evaluate on a basis to extend the determinant continuously to all functions. -/
private theorem component_subset_properActions (hQ : Q.polarBilin.Nondegenerate) :
    connectedComponentIn (actions Q) id ⊆ properActions Q := by
  let b := Module.finBasis ℂ V
  let D := fun f : V → V => b.det (f ∘ b)
  have hD : Continuous D := by
    simp only [D, Module.Basis.det_apply]
    apply Continuous.matrix_det
    exact continuous_matrix fun i j =>
      (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply (b j))
  have hdet (g : Q.IsometryEquiv Q) :
      D (fun x => g x) = g.toLinearEquiv.toLinearMap.det := by
    exact (b.det_comp g.toLinearEquiv.toLinearMap b).trans (by rw [b.det_self, mul_one])
  let C := connectedComponentIn (actions Q) id
  have hs : D '' C ⊆ {(1 : ℂ), -1} := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, rfl⟩ := connectedComponentIn_subset _ _ hf
    rw [hdet]
    exact det_sign_of_isometry Q hQ g
  have hfin : (D '' C).Finite := ((Set.finite_singleton _).insert _).subset hs
  have hpre : IsPreconnected (D '' C) := isPreconnected_connectedComponentIn.image D hD.continuousOn
  have hone : (1 : ℂ) ∈ D '' C :=
    ⟨id, mem_connectedComponentIn ⟨QuadraticMap.IsometryEquiv.refl Q, rfl⟩, b.det_self⟩
  intro f hf
  have heq : D f = 1 := hpre.isDiscrete_iff_subsingleton.mp hfin.isDiscrete ⟨f, hf, rfl⟩ hone
  obtain ⟨g, rfl⟩ := connectedComponentIn_subset _ _ hf
  exact ⟨⟨g, (hdet g).symm.trans heq⟩, rfl⟩

/-- Vary the first reflection until the first two cancel, keeping the tail fixed. -/
private theorem even_word_mem_component (l : List {z : V // Q z ≠ 0}) (hl : Even l.length) :
    (fun v => reflectionWord Q l v) ∈ connectedComponentIn (actions Q) id := by
  induction l using List.twoStepInduction with
  | nil => exact mem_connectedComponentIn ⟨QuadraticMap.IsometryEquiv.refl Q, rfl⟩
  | singleton x => simp at hl
  | cons_cons x y l ih _ =>
    have htail := ih (by
      simpa only [List.length_cons, Nat.even_add_one, Nat.odd_add_one, not_not] using hl)
    let t := reflectionWord Q (y :: l)
    let F := fun (f : V → V) (v : V) => t (f v)
    have hF : Continuous F := continuous_pi fun v =>
      t.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp (continuous_apply v)
    let S := Set.range fun z : {z : V // Q z ≠ 0} => fun v => reflection Q z z.property v
    have hpre : IsPreconnected (F '' S) := (preconnected_reflections Q).image F hF.continuousOn
    have hsub : F '' S ⊆ actions Q := by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨(reflection Q z z.property).trans t, rfl⟩
    have hshort : (fun v => reflectionWord Q l v) ∈ F '' S := by
      refine ⟨_, ⟨y, rfl⟩, ?_⟩
      funext v
      exact congrArg (reflectionWord Q l) ((reflection Q y y.property).symm_apply_apply v)
    rw [connectedComponentIn_eq htail]
    exact hpre.subset_connectedComponentIn hshort hsub ⟨_, ⟨x, rfl⟩, rfl⟩

/-- The identity component consists exactly of the determinant-one isometries. -/
theorem complexOrthogonalConnected : ComplexOrthogonalConnectedStatement.{u} := by
  intro V _ _ _ Q hQ
  refine Set.Subset.antisymm (component_subset_properActions Q hQ) ?_
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  let : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  obtain ⟨l, hl, rfl⟩ := exists_even_reflectionWord Q hQ g hg
  exact even_word_mem_component Q l hl

end Langlands.QuadraticForm
