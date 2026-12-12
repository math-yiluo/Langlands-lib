import Langlands.Representation.RealReductive.Representation
import Langlands.Representation.Archimedean.GKHilbertIrreducibility
import Langlands.Representation.Unitary.DiscretePartCriteria

/-! # An irreducible unitary constituent detected by a compact type -/

noncomputable section

set_option autoImplicit false

open Set Langlands.Analysis Langlands.Archimedean
open scoped InnerProductSpace Matrix

universe v w

namespace Langlands.RealReductive

variable {G : Type v} [Group G] [TopologicalSpace G]
  (π : HilbertRepresentation.{v, w} G) (K : Subgroup G)

/-- In an admissible unitary Hilbert representation, a nonzero vector
in the image of a compact-type intertwiner has a nonzero orthogonal
projection onto some closed irreducible invariant subspace. -/
def AdmissibleUnitaryConstituentStatement : Prop :=
  π.IsUnitary → IsAdmissibleLC π.action K →
    ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      ∀ (T : intertwiners π.action K d τ) (y : Fin d → ℂ), T.val y ≠ 0 →
        ∃ U : Submodule ℂ π.Space,
          Langlands.Analysis.IsIrreducibleSubrepresentation (linearRepresentation π.action) U ∧
            T.val y ∉ Uᗮ

set_option maxHeartbeats 850000 in
theorem admissibleUnitaryConstituent : AdmissibleUnitaryConstituentStatement π K := by
  intro hunit hadm d τ hτ T y hnonzero
  let x := T.val y
  let M := Submodule.span ℂ (Set.range fun g => π.action g x)
  let W := M.topologicalClosure
  let C := intertwiners π.action K d τ
  let e : C →ₗ[ℂ] π.Space := (LinearMap.applyₗ y).comp C.subtype
  let F := e.range
  let : FiniteDimensional ℂ C := hadm d τ hτ
  let : FiniteDimensional ℂ F := LinearMap.finiteDimensional_range e
  have hxW : x ∈ W := by
    apply Submodule.le_topologicalClosure M
    apply Submodule.subset_span
    exact ⟨1, by change π.action 1 x = x; rw [map_one, one_apply_eq_self]⟩
  let Stable (U : Submodule ℂ π.Space) : Prop := ∀ g z, z ∈ U → π.action g z ∈ U
  have hW : Stable W := by
    intro g z hz
    refine closure_minimal ?_ ((Submodule.isClosed_topologicalClosure M).preimage
      (π.action g).continuous) hz
    have hM : M ≤ M.comap (π.action g).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      apply Submodule.subset_span
      refine ⟨g * a, ?_⟩
      change π.action (g * a) x = π.action g (π.action a x)
      rw [map_mul, mul_apply_eq_comp]
    exact fun q hq => Submodule.le_topologicalClosure M (hM hq)
  have hnorm (g : G) (z : π.Space) : ‖linearRepresentation π.action g z‖ = ‖z‖ := by
    change ‖π.action g z‖ = ‖z‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hunit g z z, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have hnotorth (U : Submodule ℂ π.Space) (hstable : Stable U) (hUW : U ≤ W)
      (hU₀ : U ≠ ⊥) : x ∉ Uᗮ := by
    intro hx
    have horth (g : G) : π.action g x ∈ Uᗮ :=
      orthogonal_invariant hnorm hstable g x hx
    have hWO : W ≤ Uᗮ := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr fun _ ⟨g, hg⟩ => hg ▸ horth g) (Submodule.isClosed_orthogonal _)
    exact hU₀ (le_bot_iff.mp ((le_inf le_rfl (hUW.trans hWO)).trans U.inf_orthogonal_eq_bot.le))
  have hproj (U : Submodule ℂ π.Space) (hU : IsClosed (U : Set π.Space))
      (hstable : Stable U) (hUW : U ≤ W) (hU₀ : U ≠ ⊥) :
      ∃ z ∈ U, z ∈ F ∧ z ≠ 0 := by
    let : CompleteSpace U := hU.completeSpace_coe
    let q := U.starProjection
    let T' : C := ⟨q.toLinearMap.comp T.val, fun k z => by
      change q (T.val (τ k *ᵥ z)) = π.action (k : G) (q (T.val z))
      rw [T.property k z]
      exact starProjection_commutes_of_invariant π.action U hU hstable hunit (k : G) (T.val z)⟩
    refine ⟨q x, U.starProjection_apply_mem x, ⟨T', rfl⟩, ?_⟩
    intro hzero
    apply hnotorth U hstable hUW hU₀
    rw [← Submodule.ker_starProjection]
    exact hzero
  let Candidates : Set (Submodule ℂ π.Space) :=
    {U | U ≤ W ∧ IsClosed (U : Set π.Space) ∧ Stable U ∧ U ≠ ⊥}
  have hW₀ : W ≠ ⊥ := fun h => hnonzero ((Submodule.mem_bot ℂ).mp (h ▸ hxW))
  have hCandidates : Candidates.Nonempty :=
    ⟨W, le_rfl, Submodule.isClosed_topologicalClosure M, hW, hW₀⟩
  let size (U : Submodule ℂ π.Space) := Module.finrank ℂ (U.comap F.subtype)
  obtain ⟨U, hU, hmin⟩ := (measure size).wf.has_min Candidates hCandidates
  refine ⟨U, ⟨hU.2.1, hU.2.2.2, hU.2.2.1, ?_⟩, ?_⟩
  · intro V hVU hV hVi
    by_cases hV₀ : V = ⊥
    · exact Or.inl hV₀
    apply Or.inr
    by_contra hne
    let Z := U ⊓ Vᗮ
    have hZc : IsClosed (Z : Set π.Space) := hU.2.1.inter (Submodule.isClosed_orthogonal _)
    have hZi : Stable Z := fun g z hz =>
      ⟨hU.2.2.1 g z hz.1, orthogonal_invariant hnorm hVi g z hz.2⟩
    have hZ₀ : Z ≠ ⊥ := by
      let : CompleteSpace V := hV.completeSpace_coe
      intro hbot
      apply hne
      refine le_antisymm hVU fun z hz => ?_
      have hres : z - V.starProjection z ∈ Z :=
        ⟨U.sub_mem hz (hVU (V.starProjection_apply_mem _)), V.sub_starProjection_mem_orthogonal z⟩
      have hzero := (Submodule.mem_bot ℂ).mp (hbot ▸ hres)
      rw [sub_eq_zero.mp hzero]
      exact V.starProjection_apply_mem z
    obtain ⟨z, hzZ, hzF, hz₀⟩ := hproj Z hZc hZi (inf_le_left.trans hU.1) hZ₀
    have hlt : V.comap F.subtype < U.comap F.subtype := by
      apply lt_of_le_not_ge (Submodule.comap_mono hVU)
      intro h
      let z' : F := ⟨z, hzF⟩
      have hzV : z ∈ V := h (show z' ∈ U.comap F.subtype from hzZ.1)
      exact hz₀ ((Submodule.mem_bot ℂ).mp
        (V.inf_orthogonal_eq_bot ▸ (show z ∈ V ⊓ Vᗮ from ⟨hzV, hzZ.2⟩)))
    exact hmin V ⟨hVU.trans hU.1, hV, hVi, hV₀⟩ (Submodule.finrank_lt_finrank_of_lt hlt)
  · exact hnotorth U hU.2.2.1 hU.1 hU.2.2.2

end Langlands.RealReductive
