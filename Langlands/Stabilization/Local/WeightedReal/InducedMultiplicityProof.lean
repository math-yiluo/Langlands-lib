import Langlands.Stabilization.Local.WeightedReal.InducedMultiplicity
import Langlands.Representation.RealReductive.UnitaryFiniteLengthDecompositionProof
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.Archimedean.StarPolarUnitaryMultiplicity
import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-! # Estimating compact multiplicities through a finite orthogonal decomposition -/

noncomputable section

open Langlands.RealReductive Langlands.Archimedean
open Langlands.TraceFormula.IsotypicTrace (restrictAction restrictAction_irreducible restrictAction_inner)
open Langlands.Analysis (starProjection_map_comm)
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

namespace InducedMultiplicity

/-- A vector whose orthogonal projections onto a family of subspaces with sum the whole
space all vanish is zero. -/
private theorem separates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (W : Fin n → Submodule ℂ E) [∀ i, (W i).HasOrthogonalProjection]
    (hW : (⨆ i, W i) = ⊤) {x : E} (hx : ∀ i, (W i).orthogonalProjectionOnto x = 0) : x = 0 := by
  have h : (⨆ i, W i) ≤ (ℂ ∙ x)ᗮ := by
    refine iSup_le fun i y hy => Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_
    exact ((W i).orthogonalProjectionOnto_eq_zero_iff.mp (hx i)) y hy
  rw [hW] at h
  have hxx : x ∈ (ℂ ∙ x)ᗮ := h Submodule.mem_top
  exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hxx)

/-- A unitary admissible representation with finite length Harish-Chandra module has a
linear compact type multiplicity bound whose constant is the number of summands of a finite
orthogonal decomposition into irreducible closed invariant subspaces. -/
private theorem multiplicity {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,w} G)
    (hu : π.IsUnitary) (hπ : IsAdmissibleFinite R π) :
    ∃ n : ℕ, HasKTypeMultiplicityBound R π n := by
  obtain ⟨n, W, hW, _, hspan⟩ := unitaryFiniteLengthDecomposition 𝔸 G R π
    (harishChandraKAction R _) (harishChandraLieAction R _) hu hπ.1
    (isHarishChandraModuleOf_harishChandra R _) hπ.2.1
  let comp (i : Fin n) : CompleteSpace (W i) :=
    completeSpace_coe_iff_isComplete.mpr (hW i).1.isComplete
  let σ (i : Fin n) := restrictAction π.action (W i) (hW i).2.2.1
  have hnorm (g : G) (x : π.Space) : ‖linearRepresentation π.action g x‖ = ‖x‖ := by
    change ‖π.action g x‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  refine ⟨n, ?_⟩
  intro d τ hτ hirr
  let L (i : Fin n) := intertwiners (σ i) R.maximalCompact d τ
  have hL (i : Fin n) : FiniteDimensional ℂ (L i) ∧ Module.finrank ℂ (L i) ≤ d := by
    have hcont : Continuous (fun z : G × W i => σ i z.1 z.2) := by
      refine Continuous.subtype_mk ?_ _
      exact π.continuous_action.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hsub : IsTopologicallyIrreducible (σ i) :=
      ⟨Submodule.nontrivial_iff_ne_bot.mpr (hW i).2.1,
        restrictAction_irreducible π.action (W i) (hW i).2.2.1 (hW i).2.2.2⟩
    exact finrank_intertwiners_le_of_isStarPolar R.complexMatrixRealization
      R.isEmbedding_complexMatrixRealization R.isStarPolar_complexMatrixRealization
      R.maximalCompact R.unitaryPreimage_complexMatrixRealization.symm (σ i) hcont
      (restrictAction_inner π.action (W i) (hW i).2.2.1 hu) hsub d τ hτ hirr
  let fd (i : Fin n) := (hL i).1
  let A := intertwiners π.action R.maximalCompact d τ
  let project (i : Fin n) : A →ₗ[ℂ] L i :=
    { toFun := fun T => ⟨(W i).orthogonalProjectionOnto.toLinearMap.comp T.val, by
        intro k x
        apply Subtype.ext
        change (W i).starProjection (T.val _) = π.action k ((W i).starProjection (T.val x))
        rw [T.property k x]
        exact starProjection_map_comm (linearRepresentation π.action) hnorm
          (hW i).2.2.1 k (T.val x)⟩
      map_add' := by
        intro T U
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        exact map_add (W i).orthogonalProjectionOnto (T.val x) (U.val x)
      map_smul' := by
        intro c T
        apply Subtype.ext
        exact LinearMap.comp_smul _ c T.val }
  let e := LinearMap.pi project
  have hinj : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).mpr
    intro T hT
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact separates W hspan fun i => congrArg (fun f : L i => f.val x) (congrFun hT i)
  refine ⟨hπ.1 d τ hτ, ?_⟩
  have hle : Module.finrank ℂ A ≤ n * d := by
    refine (LinearMap.finrank_le_finrank_of_injective hinj).trans ?_
    rw [Module.finrank_pi_fintype]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hL i).2)
  exact_mod_cast hle

end InducedMultiplicity

/-- Transfer the bound for finite length data by compact Frobenius reciprocity. -/
theorem inducedMultiplicity : InducedMultiplicityStatement.{u,v,w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P σ hu hσ
  obtain ⟨n, hn⟩ := InducedMultiplicity.multiplicity P.zeroLevi σ hu hσ
  exact ⟨n, hn, fun ν => ⟨P.isAdmissible_normalizedInduction σ ν hσ.1,
    P.hasKTypeMultiplicityBound_normalizedInduction σ ν n hn⟩⟩

end Langlands.Stabilization.Local.WeightedReal
