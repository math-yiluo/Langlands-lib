import Langlands.AbelianScheme.NodalNormalization
import WeilConjectures.Mathlib.AlgebraicGeometry.Scheme

/-! # Spanning edges of the dual graph of a nodal curve -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme.NodalNormalization

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  (D : NodalNormalization p)

/-- The selected edges connect all components. A predicate on components which is constant
across each selected edge is constant on the vertices. -/
def SpansComponents (F : Finset (Fin D.numNodes)) : Prop :=
  ∀ (P : Fin D.numComponents → Prop),
    (∀ e ∈ F, P (D.branch true e) ↔ P (D.branch false e)) → ∀ i j, P i ↔ P j

theorem SpansComponents.eq {F : Finset (Fin D.numNodes)} (hF : D.SpansComponents F)
    {A : Sort v} (a : Fin D.numComponents → A)
    (ha : ∀ e ∈ F, a (D.branch true e) = a (D.branch false e)) (i j : Fin D.numComponents) :
    a i = a j :=
  (hF (fun z ↦ a z = a j) (fun e he ↦ by rw [ha e he]) i j).2 rfl

/-- A nonempty pinched scheme has at least one normalization component. -/
theorem nonempty_components [Nonempty X] : Nonempty (Fin D.numComponents) := by
  by_contra! h
  have : Nontrivial Γ(X, ⊤) := (X.presheaf.Γgerm (Classical.arbitrary X)).hom.domain_nontrivial
  exact zero_ne_one (D.injective_app ⊤ (a₁ := 0) (a₂ := 1) (funext fun i ↦ isEmptyElim i))

/-- On a connected curve a union of components closed under the two branches of every node
has constant indicator. Its indicator descends to an idempotent on the curve. -/
theorem spansComponents_univ [ConnectedSpace X] : D.SpansComponents Finset.univ := by
  classical
  intro P hP
  let g (i : Fin D.numComponents) : Γ(D.C i, D.ν i ⁻¹ᵁ ⊤) := if P i then 1 else 0
  obtain ⟨f, hf⟩ := D.exists_app_eq ⊤ g (fun e _ _ ↦ by
    have he := hP e (Finset.mem_univ e)
    by_cases h : P (D.branch true e)
    · simp only [g, ite_eq_left h, ite_eq_left (he.mp h), map_one]
    · simp only [g, ite_eq_right h, ite_eq_right (mt he.mpr h), map_zero])
  have hff : IsIdempotentElem f := by
    apply D.injective_app ⊤
    funext i
    change (D.ν i).app ⊤ (f * f) = (D.ν i).app ⊤ f
    rw [map_mul ((D.ν i).app ⊤).hom, hf i]
    by_cases hi : P i
    · simp only [g, ite_eq_left hi, one_mul]
    · simp only [g, ite_eq_right hi, zero_mul]
  have nontriv (i : Fin D.numComponents) : Nontrivial Γ(D.C i, D.ν i ⁻¹ᵁ ⊤) := by
    have : GeometricallyConnected (D.c i) := (D.isSmoothProperCurve i).2.2
    obtain ⟨z, _⟩ := (D.c i).surjective default
    exact ((D.C i).presheaf.Γgerm z).hom.domain_nontrivial
  rcases (Scheme.connectedSpace_iff_isIdempotentElem X).1 inferInstance f hff with h | h
  · have hn (i) : ¬ P i := by
      intro hi
      simpa only [h, g, ite_eq_left hi, map_zero, zero_ne_one] using hf i
    simp [hn]
  · have hy (i) : P i := by
      by_contra hi
      simpa only [h, g, ite_eq_right hi, map_one, one_ne_zero] using hf i
    simp [hy]

/-- Every assignment of ratios on these edges comes from labels at their endpoints. -/
def RealizesEdgeRatios (F : Finset (Fin D.numNodes)) : Prop :=
  ∀ (A : Type u) [CommGroup A] (w : Fin D.numNodes → A),
    ∃ a : Fin D.numComponents → A, ∀ e ∈ F, a (D.branch true e) / a (D.branch false e) = w e

/-- There is a spanning set of edges on which all ratios can be prescribed independently. -/
theorem exists_spanningEdges [ConnectedSpace X] :
    ∃ F : Finset (Fin D.numNodes), D.RealizesEdgeRatios F ∧ D.SpansComponents F := by
  classical
  let choices := Finset.univ.filter D.RealizesEdgeRatios
  have mem_choices (F) : F ∈ choices ↔ D.RealizesEdgeRatios F := by simp [choices]
  have hne : choices.Nonempty := ⟨∅, (mem_choices ∅).2 fun _ _ _ ↦ ⟨fun _ ↦ 1, by simp⟩⟩
  obtain ⟨F, hF, hmax⟩ := choices.exists_max_image Finset.card hne
  have hrat := (mem_choices F).1 hF
  refine ⟨F, hrat, fun P hP ↦ D.spansComponents_univ P fun e _ ↦ ?_⟩
  by_contra hcross
  have heF : e ∉ F := fun he ↦ hcross (hP e he)
  have hgood : D.RealizesEdgeRatios (insert e F) := by
    intro A _ w
    obtain ⟨a, ha⟩ := hrat A w
    let Q (i : Fin D.numComponents) := P i ↔ P (D.branch true e)
    have ht : Q (D.branch true e) := Iff.rfl
    have hf : ¬ Q (D.branch false e) := fun h ↦ hcross h.symm
    let c := w e * a (D.branch false e) / a (D.branch true e)
    refine ⟨fun i ↦ if Q i then c * a i else a i, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · simp [ht, hf, c]
    · have hq : Q (D.branch true z) ↔ Q (D.branch false z) := by
        unfold Q
        rw [hP z hz]
      by_cases h : Q (D.branch true z)
      · simpa [h, hq.mp h] using ha z hz
      · simpa [h, mt hq.mpr h] using ha z hz
  have hle := hmax _ ((mem_choices _).2 hgood)
  simp [Finset.card_insert_of_notMem heF] at hle

end Langlands.AbelianScheme.NodalNormalization
