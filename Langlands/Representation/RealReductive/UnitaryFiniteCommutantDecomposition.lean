import Langlands.Representation.RealReductive.HilbertCommutantCount
import Langlands.Representation.RealReductive.OrthogonalSumRegularCharacter
import Langlands.Representation.Unitary.DiscretePartHilbertSum

/-! # Orthogonal decomposition from a finite-dimensional commutant -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace
open Langlands.Analysis Langlands.Archimedean

namespace Langlands.RealReductive.HilbertRepresentation

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
  (π : HilbertRepresentation.{u, v} G)

/-- A finite orthogonal sum of irreducible unitary representations with at most `bound`
summands. -/
def HasFiniteUnitaryOrthogonalDecomposition (bound : ℕ) : Prop :=
  ∃ (n : ℕ) (pieces : Fin n → HilbertRepresentation.{u, v} G),
    n ≤ bound ∧ (∀ i, (pieces i).IsUnitary) ∧ π.IsOrthogonalSumOf pieces

private def commutantEval (x : π.Space) : π.commutant →ₗ[ℂ] π.Space :=
  (ContinuousLinearMap.apply ℂ π.Space x).toLinearMap.comp π.commutant.toSubmodule.subtype

private theorem closedInvariantSubmodule_irreducible (V : Submodule ℂ π.Space)
    (hV : IsIrreducibleSubrepresentation
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π.action) V) :
    (π.closedInvariantSubmodule V hV.1 (fun g x => hV.2.2.1 g x x.property)).IsIrreducible := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hV.2.1, ?_⟩
  intro W hc hi
  let U := W.map V.subtype
  have hUc : IsClosed (U : Set π.Space) :=
    hV.1.isClosedEmbedding_subtypeVal.isClosedMap _ hc
  have hUi (g : G) (x : π.Space) (hx : x ∈ U) : π.action g x ∈ U := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨_, hi g y hy, rfl⟩
  have hinj := Submodule.map_injective_of_injective V.injective_subtype
  rcases hV.2.2.2 U (Submodule.map_subtype_le _ _) hUc hUi with h | h
  · apply Or.inl
    apply hinj
    change U = (⊥ : Submodule ℂ V).map V.subtype
    rwa [Submodule.map_bot]
  · apply Or.inr
    apply hinj
    change U = (⊤ : Submodule ℂ V).map V.subtype
    rwa [Submodule.map_subtype_top]

/-- A unitary Hilbert representation with finite-dimensional commutant is a finite
orthogonal sum of irreducibles, bounded in number by the dimension of the commutant. -/
theorem exists_isOrthogonalSumOf_of_finiteDimensional_commutant (hπ : π.IsUnitary)
    [FiniteDimensional ℂ π.commutant] :
    π.HasFiniteUnitaryOrthogonalDecomposition (Module.finrank ℂ π.commutant) := by
  classical
  let ρ : Representation ℂ G π.Space :=
    ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π.action
  have hρ (g : G) (x : π.Space) : ‖ρ g x‖ = ‖x‖ := by
    change ‖π.action g x‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hπ g x x, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have hproj (V : Submodule ℂ π.Space) [V.HasOrthogonalProjection]
      (hV : ∀ g, ∀ x ∈ V, ρ g x ∈ V) : V.starProjection ∈ π.commutant := by
    refine (Subalgebra.mem_centralizer_iff ℂ).mpr ?_
    rintro _ ⟨g, rfl⟩
    ext x
    exact (starProjection_map_of_invariant ρ hρ V hV g x).symm
  have hd : discretePart ρ = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    apply mem_discretePart_of_starProjection_mem ρ hρ x (π.commutantEval x).range
    intro V _ hV
    exact ⟨⟨V.starProjection, hproj V hV⟩, rfl⟩
  obtain ⟨A, hA, horth, hspan⟩ := exists_orthogonal_irreducible_family ρ hρ
  let (i : A) : CompleteSpace i.val := (hA i i.property).1.completeSpace_coe
  let projections (i : A) : π.commutant :=
    ⟨i.val.starProjection, hproj i (hA i i.property).2.2.1⟩
  have hlin : LinearIndependent ℂ projections := by
    refine linearIndependent_iff'.mpr fun s c hc i hi => ?_
    obtain ⟨x, hx, hx0⟩ := (i.val.ne_bot_iff).mp (hA i i.property).2.1
    have heval := congrArg (π.commutantEval x) hc
    simp only [map_sum, map_smul, map_zero] at heval
    rw [Finset.sum_eq_single_of_mem i hi] at heval
    · change c i • i.val.starProjection x = 0 at heval
      rw [Submodule.starProjection_eq_self_iff.mpr hx] at heval
      exact (smul_eq_zero.mp heval).resolve_right hx0
    · intro j _ hji
      change c j • j.val.starProjection x = 0
      have horthji := horth j.property i.property (fun h => hji (Subtype.ext h))
      rw [(j.val.starProjection_apply_eq_zero_iff).mpr (horthji.ge hx), smul_zero]
  let : Finite A := hlin.finite
  let : Fintype A := Fintype.ofFinite A
  let e := (Fintype.equivFin A).symm
  let V (i : Fin (Fintype.card A)) : Submodule ℂ π.Space := (e i).val
  have hV (i : Fin (Fintype.card A)) : IsIrreducibleSubrepresentation ρ (V i) :=
    hA (e i) (e i).property
  let (i : Fin (Fintype.card A)) : CompleteSpace (V i) := (hV i).1.completeSpace_coe
  let pieces (i : Fin (Fintype.card A)) :=
    π.closedInvariantSubmodule (V i) (hV i).1 (fun g x => (hV i).2.2.1 g x x.property)
  let j (i : Fin (Fintype.card A)) : (V i) →ₗᵢ[ℂ] π.Space := (V i).subtypeₗᵢ
  have hpieceOrth : OrthogonalFamily ℂ (fun i => V i) j := by
    intro i k hik x y
    exact (horth (e i).property (e k).property
      (fun h => hik (e.injective (Subtype.ext h)))).inner_eq x.property y.property
  have hclosure : (⨆ i, V i).topologicalClosure = ⊤ := by
    change (⨆ i, (e i).val : Submodule ℂ π.Space).topologicalClosure = ⊤
    rw [e.iSup_comp, ← sSup_eq_iSup', hspan, hd]
  refine ⟨Fintype.card A, pieces, hlin.fintype_card_le_finrank, ?_, ?_⟩
  · intro i g x y
    exact hπ g (show V i from x).val (show V i from y).val
  · refine ⟨j, fun i => ⟨closedInvariantSubmodule_irreducible π (V i) (hV i), fun _ _ => rfl⟩,
      hpieceOrth, fun x => ?_⟩
    have hrange : LinearMap.range hpieceOrth.linearIsometry.toLinearMap = ⊤ := by
      rw [hpieceOrth.range_linearIsometry]
      simpa only [j, Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype] using hclosure
    obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hrange x
    change hpieceOrth.linearIsometry w = x at hw
    rw [hpieceOrth.linearIsometry_apply, tsum_fintype] at hw
    exact ⟨fun i => w i, hw⟩

end Langlands.RealReductive.HilbertRepresentation
