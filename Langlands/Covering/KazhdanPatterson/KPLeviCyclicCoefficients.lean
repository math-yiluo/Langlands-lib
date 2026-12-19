import Langlands.Analysis.HilbertSumTransport
import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Mathlib.RepresentationTheory.Subrepresentation

/-! # Finite-dimensional families of coefficients in a cyclic representation -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Submodule
open scoped InnerProductSpace

variable {G H E F : Type} [Group G] [Group H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ρ : Representation ℂ G E} {σ : Representation ℂ G F} {v : E}

/-- The coefficients obtained by acting on the second vector with bounded
operators from the commutant lie in a finite-dimensional space of functions. -/
def HasFiniteCyclicCoefficients (ρ : Representation ℂ G E) (v : E) : Prop :=
  ∃ W : Submodule ℂ (G → ℂ), FiniteDimensional ℂ W ∧
    ∀ A : E →L[ℂ] E, (∀ g x, A (ρ g x) = ρ g (A x)) → (fun g => ⟪ρ g v, A v⟫_ℂ) ∈ W

namespace HasFiniteCyclicCoefficients

/-- Pass to the closed invariant subspace containing the vector. -/
theorem restrict (h : HasFiniteCyclicCoefficients ρ v) (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (S : Submodule ℂ E) [S.HasOrthogonalProjection] (hv : v ∈ S)
    (π : Representation ℂ G S) (he : ∀ g (x : S), (π g x : E) = ρ g x) :
    HasFiniteCyclicCoefficients π ⟨v,hv⟩ := by
  have hi (g : G) (x : E) (hx : x ∈ S) : ρ g x ∈ S := he g ⟨x,hx⟩ ▸ (π g ⟨x,hx⟩).property
  obtain ⟨W,hW,h⟩ := h
  refine ⟨W,hW,fun A hA => ?_⟩
  let B := S.subtypeL ∘L A ∘L S.orthogonalProjectionOnto
  have hB (g : G) (x : E) : B (ρ g x) = ρ g (B x) := by
    have hp : S.orthogonalProjectionOnto (ρ g x) = π g (S.orthogonalProjectionOnto x) := by
      apply Subtype.ext
      rw [he]
      exact starProjection_map_comm ρ hn hi g x
    simp only [B, ContinuousLinearMap.comp_apply, subtypeL_apply, hp, hA, he]
  have hw := h B hB
  have hb : B v = (A ⟨v,hv⟩ : E) := by
    change (A (S.orthogonalProjectionOnto (⟨v,hv⟩ : S)) : E) = _
    rw [orthogonalProjectionOnto_mem_subspace_eq_self]
  simpa only [hb, coe_inner, he] using hw

private theorem discrete_of_cyclic [CompleteSpace E] (h : HasFiniteCyclicCoefficients ρ v)
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (hc : ∀ w : E, (∀ g, ⟪ρ g v, w⟫_ℂ = 0) → w = 0) :
    v ∈ discretePart ρ := by
  obtain ⟨W,hW,h⟩ := h
  let L : E →ₗ[ℂ] G → ℂ := LinearMap.pi fun g => (innerSL ℂ (ρ g v)).toLinearMap
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro w hw
    exact hc w (fun g => congrFun hw g)
  let M := W.comap L
  have : FiniteDimensional ℂ M := FiniteDimensional.of_injective
    ((L.comp M.subtype).codRestrict W (fun x => x.property))
    (fun x y he => Subtype.ext (hi (congrArg Subtype.val he)))
  apply mem_discretePart_of_starProjection_mem ρ hn v M
  intro V _ hV
  exact h V.starProjection (starProjection_map_comm ρ hn hV)

/-- Finite coefficient dimension suffices for discreteness even if the ambient
representation has infinite multiplicities. -/
theorem mem_discretePart (h : HasFiniteCyclicCoefficients ρ v) (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    [CompleteSpace E] : v ∈ discretePart ρ := by
  let D := span ℂ (Set.range fun g => ρ g v)
  let S := D.topologicalClosure
  have hs : IsClosed (S : Set E) := D.isClosed_topologicalClosure
  have : CompleteSpace S := hs.completeSpace_coe
  have hv : v ∈ S := D.le_topologicalClosure (subset_span ⟨1, by simp⟩)
  have hi (g : G) (x : E) (hx : x ∈ S) : ρ g x ∈ S := by
    let L := boundedAction ρ hn g
    have hd : D ≤ S.comap L.toLinearMap := by
      apply span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact D.le_topologicalClosure (subset_span ⟨g * a, by simp [L, map_mul]⟩)
    exact D.topologicalClosure_minimal hd (hs.preimage L.continuous) hx
  let R : Subrepresentation ρ := ⟨S, fun g _ hx => hi g _ hx⟩
  let π : Representation ℂ G S := R.toRepresentation
  have he (g : G) (x : S) : (π g x : E) = ρ g x := rfl
  have hc (w : S) (hw : ∀ g, ⟪π g ⟨v,hv⟩, w⟫_ℂ = 0) : w = 0 := by
    let L := innerSL ℂ (w : E)
    have hd : D ≤ L.ker := by
      apply span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact inner_eq_zero_symm.mp (show ⟪ρ g v, (w : E)⟫_ℂ = 0 from hw g)
    have hh : ⟪w, w⟫_ℂ = 0 := D.topologicalClosure_minimal hd L.isClosed_ker w.property
    exact inner_self_eq_zero.mp hh
  have hd := (h.restrict hn S hv π he).discrete_of_cyclic (fun g x => hn g x) hc
  have hl : discretePart π ≤ (discretePart ρ).comap S.subtype := by
    refine discretePart_le_of_forall_le π ((isClosed_topologicalClosure _).preimage continuous_subtype_val) ?_
    intro P hP
    exact map_le_iff_le_comap.mp (le_discretePart ρ (hP.map_subtype S hs he))
  exact hl hd

/-- A bounded intertwiner preserves finite coefficient dimension. -/
theorem map [CompleteSpace E] [CompleteSpace F] (h : HasFiniteCyclicCoefficients ρ v)
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (hm : ∀ g x, ‖σ g x‖ = ‖x‖)
    (T : E →L[ℂ] F) (he : ∀ g x, T (ρ g x) = σ g (T x)) :
    HasFiniteCyclicCoefficients σ (T v) := by
  have ha (g : G) (y : F) : T.adjoint (σ g y) = ρ g (T.adjoint y) := by
    apply ext_inner_left ℂ
    intro x
    obtain ⟨x,rfl⟩ := (show Function.Surjective (ρ g) from fun x => ⟨ρ g⁻¹ x, map_map_inv ρ g x⟩) x
    rw [ContinuousLinearMap.adjoint_inner_right, he, inner_map_map_of_norm hm,
      inner_map_map_of_norm hn, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨W,hW,h⟩ := h
  refine ⟨W,hW,fun A hA => ?_⟩
  have hw := h (T.adjoint ∘L A ∘L T) (by
    intro g x
    simp only [ContinuousLinearMap.comp_apply, he, hA, ha])
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, he] using hw

/-- Pass from a subgroup to the whole group if the coefficients are given
by finitely many translates of subgroup coefficients, with scalar weights
independent of the operator from the commutant. -/
theorem of_finite_translates {ι : Type} [Finite ι] (f : H →* G)
    (h : HasFiniteCyclicCoefficients (ρ.comp f) v) (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (r : ι → G) (hr : ∀ i a, Commute (r i) (f a))
    (ht : ∀ g, ∃ (i : ι) (a : H) (c : ℂ), ∀ A : E →L[ℂ] E,
      (∀ t x, A (ρ t x) = ρ t (A x)) → ⟪ρ g v, A v⟫_ℂ = c * ⟪ρ (f a) v, ρ (r i) (A v)⟫_ℂ) :
    HasFiniteCyclicCoefficients ρ v := by
  obtain ⟨W,hW,h⟩ := h
  choose i a c ht using ht
  let L : (ι → W) →ₗ[ℂ] G → ℂ := {
    toFun := fun b g => c g * (b (i g)).val (a g)
    map_add' := by intro x y; ext g; simp [mul_add]
    map_smul' := by intro t x; ext g; simp [mul_left_comm] }
  refine ⟨L.range,inferInstance,fun A hA => ?_⟩
  have hw (j : ι) : (fun b => ⟪ρ (f b) v, ρ (r j) (A v)⟫_ℂ) ∈ W := by
    apply h (boundedAction ρ hn (r j) ∘L A)
    intro b x
    change ρ (r j) (A (ρ (f b) x)) = ρ (f b) (ρ (r j) (A x))
    rw [hA, ← Module.End.mul_apply, ← map_mul, (hr j b).eq, map_mul, Module.End.mul_apply]
  exact ⟨fun j => ⟨_, hw j⟩, funext fun g => (ht g A hA).symm⟩

end HasFiniteCyclicCoefficients
end Langlands.KazhdanPatterson
