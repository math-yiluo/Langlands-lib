import Langlands.Representation.RealReductive.AdmissibleUnitaryConstituent
import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Langlands.Representation.Archimedean.StandardModule

/-! # Irreducible projections of compact-finite vectors -/

noncomputable section

set_option autoImplicit false

open Matrix Langlands.Archimedean Langlands.FiniteVectors

namespace Langlands.RealReductive

universe v w

variable {G : Type v} [Group G] [TopologicalSpace G]
  (π : HilbertRepresentation.{v, w} G) (K : Subgroup G)

private theorem compactFiniteMatrixWitness {x : π.Space}
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) K) :
    ∃ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ ∧
      ∃ (T : intertwiners π.action K d τ) (y : Fin d → ℂ), T.val y = x := by
  let ρ := (linearRepresentation π.action).comp K.subtype
  let W := orbitSubrepresentation ρ x
  let : FiniteDimensional ℂ W.toSubmodule := hx
  let d := Module.finrank ℂ W.toSubmodule
  let b : Module.Basis (Fin d) ℂ W.toSubmodule := Module.finBasis ℂ _
  let τ : K →* Matrix (Fin d) (Fin d) ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp W.toRepresentation
  let T : (Fin d → ℂ) →ₗ[ℂ] π.Space := W.toSubmodule.subtype.comp b.equivFun.symm.toLinearMap
  have hmul (k : K) (z : W.toSubmodule) :
      τ k *ᵥ b.equivFun z = b.equivFun (W.toRepresentation k z) :=
    LinearMap.toMatrix_mulVec_repr b b (W.toRepresentation k) z
  have hT : T ∈ intertwiners π.action K d τ := by
    intro k y
    obtain ⟨z, rfl⟩ := b.equivFun.surjective y
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, hmul, LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨d, τ, ?_, ⟨T, hT⟩, b.equivFun ⟨x, self_mem_orbitSpan ρ x⟩, ?_⟩
  · refine continuous_matrix fun i j => ?_
    have hact : Continuous fun k : K => W.toRepresentation k (b j) :=
      continuous_induced_rng.mpr
        (π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
    change Continuous fun k : K => (LinearMap.toMatrix b b (W.toRepresentation k)) i j
    simp only [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
    exact (b.coord i).continuous_of_finiteDimensional.comp hact
  · change ((b.equivFun.symm (b.equivFun ⟨x, self_mem_orbitSpan ρ x⟩) :
      W.toSubmodule) : π.Space) = x
    rw [LinearEquiv.symm_apply_apply]

/-- Every nonzero compact-finite vector of an admissible unitary representation
has nonzero projection to an irreducible unitary summand. -/
def AdmissibleUnitaryFiniteVectorProjectionStatement : Prop :=
  π.IsUnitary → IsAdmissibleLC π.action K →
    ∀ x : π.Space, x ≠ 0 → x ∈ kFiniteVectors (linearRepresentation π.action) K →
      ∃ (δ : HilbertRepresentation.{v, w} G) (j : δ.Space →ₗᵢ[ℂ] π.Space)
        (Q : π.Space →L[ℂ] δ.Space),
        δ.IsIrreducible ∧ δ.IsUnitary ∧ Q x ≠ 0 ∧
        (∀ g y, j (δ.action g y) = π.action g (j y)) ∧
        (∀ g y, Q (π.action g y) = δ.action g (Q y)) ∧
        Function.LeftInverse Q j

set_option maxHeartbeats 650000 in
theorem admissibleUnitaryFiniteVectorProjection :
    AdmissibleUnitaryFiniteVectorProjectionStatement π K := by
  intro hunit hadm x hx hK
  obtain ⟨d, τ, hτ, T, y, hy⟩ := compactFiniteMatrixWitness π K hK
  obtain ⟨U, ⟨hclosed, hne, hstable, hirr⟩, hproj⟩ :=
    admissibleUnitaryConstituent π K hunit hadm d τ hτ T y (fun h => hx (hy.symm.trans h))
  let : CompleteSpace U := hclosed.completeSpace_coe
  let stable (g : G) (z : U) : π.action g z ∈ U := hstable g z z.property
  let act := invariantSubmoduleRepresentation π.action U stable
  let δ : HilbertRepresentation.{v, w} G :=
    ⟨U, act, isContinuousRepresentation_invariantSubmodule π.action U stable π.continuous_action⟩
  refine ⟨δ, U.subtypeₗᵢ, U.orthogonalProjectionOnto, ?_,
    inner_invariantSubmoduleRepresentation π.action U stable hunit, ?_, ?_, ?_, ?_⟩
  · refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hne, fun V hV hVinvar => ?_⟩
    let W := V.map U.subtype
    have hWU : W ≤ U := by
      rintro _ ⟨z, _, rfl⟩
      exact z.property
    have hW : IsClosed (W : Set π.Space) := by
      rw [Submodule.map_coe]
      exact hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ hV
    have hWinvar (g : G) (z : π.Space) (hz : z ∈ W) :
        linearRepresentation π.action g z ∈ W := by
      obtain ⟨a, ha, rfl⟩ := hz
      exact ⟨δ.action g a, hVinvar g a ha, rfl⟩
    have hinj := Submodule.map_injective_of_injective U.injective_subtype
    rcases hirr W hWU hW hWinvar with hbot | htop
    · exact Or.inl (hinj (hbot.trans (Submodule.map_bot U.subtype).symm))
    · exact Or.inr (hinj (htop.trans (Submodule.map_subtype_top U).symm))
  · intro hz
    apply hproj
    rw [hy]
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hz
  · exact fun _ _ => rfl
  · intro g z
    apply Subtype.ext
    exact starProjection_commutes_of_invariant π.action U hclosed hstable hunit g z
  · intro z
    apply Subtype.ext
    exact Submodule.starProjection_eq_self_iff.mpr z.property

end Langlands.RealReductive
