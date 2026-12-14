import Langlands.Representation.RealReductive.CartanTraceBlocks
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.Unitary.CompactUnitaryHilbertBasis

/-! # Compact blocks of a unitary representation -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Analysis Module
open scoped InnerProductSpace

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {π : HilbertRepresentation.{v,w} G}

local notation "K" => R.maximalCompact
local notation "H" => harishChandraSpace R π.toFrechet

private theorem norm_compact_action (hu : π.IsUnitary) (κ : Representation ℂ K π.Space)
    (hκ : ∀ k x, κ k x = π.action (k : G) x) (k : K) (x : π.Space) : ‖κ k x‖ = ‖x‖ := by
  rw [hκ, @norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ x, hu]

theorem exists_compactTraceBlocks (hu : π.IsUnitary) (κ : Representation ℂ K π.Space)
    (hκ : ∀ k x, κ k x = π.action (k : G) x) :
    ∃ B : Set (Submodule ℂ π.Space),
      (∀ i : B, IsIrreducibleSubrepresentation κ i.val) ∧
      (∀ i : B, FiniteDimensional ℂ i.val) ∧
      (∀ i j : B, i ≠ j → ∀ (x : i.val) (y : j.val), ⟪(x : π.Space), (y : π.Space)⟫_ℂ = 0) ∧
      (⨆ i : B, i.val).topologicalClosure = ⊤ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have hc (x : π.Space) : Continuous (fun k => κ k x) := by
    simp only [hκ]
    exact π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  obtain ⟨B, hB, ho, hd⟩ := exists_orthogonal_irreducible_family_of_compact κ
    (norm_compact_action hu κ hκ) hc
  refine ⟨B, fun i => (hB _ i.prop).1, fun i => (hB _ i.prop).2, ?_, ?_⟩
  · intro i j hij x y
    exact (ho i.prop j.prop (fun he => hij (Subtype.ext he))).inner_eq x.prop y.prop
  · rwa [← sSup_eq_iSup']

variable {I : Type w}

set_option maxHeartbeats 800000 in
/-- The irreducible compact blocks admit differentials and their highest weight
multiplicities add up to those in the Harish-Chandra module. -/
theorem compactTraceBlockDifferentials [ConnectedSpace G] (ht : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) (hu : π.IsUnitary) (hirr : π.IsIrreducible)
    {ρ : Representation ℂ K H} {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ H}
    (hHC : IsHarishChandraModuleOf R π.toFrechet ρ d) (κ : Representation ℂ K π.Space)
    (hκ : ∀ k x, κ k x = π.action (k : G) x) (B : I → Submodule ℂ π.Space)
    (hB : ∀ i, IsIrreducibleSubrepresentation κ (B i)) [∀ i, FiniteDimensional ℂ (B i)]
    (ho : ∀ i j, i ≠ j → ∀ (x : B i) (y : B j), ⟪(x : π.Space), (y : π.Space)⟫_ℂ = 0)
    (hd : (⨆ i, B i).topologicalClosure = ⊤) :
    let σ := fun i => (⟨B i, fun k _ hx => (hB i).2.2.1 k _ hx⟩ : Subrepresentation κ).toRepresentation
    (∀ i, ∀ U : Submodule ℂ (B i), (∀ k, ∀ x ∈ U, σ i k x ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    ∃ δ : ∀ i, R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (B i), (∀ i, R.IsKTypeDifferential (σ i) (δ i)) ∧
      ∀ ν : 𝔱 →ₗ[ℝ] ℂ,
      let b := fun i => R.compactCartanKHighestWeightSpace ht Δ (δ i) ν
      let U := R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) d ν
      HasSum (fun i => (finrank ℂ (b i) : ℂ)) (finrank ℂ U : ℂ) ∧
      HasSum (fun i => ‖(finrank ℂ (b i) : ℂ)‖) ‖(finrank ℂ U : ℂ)‖ := by
  intro σ
  have hi (i : I) (U : Submodule ℂ (B i)) (h : ∀ k, ∀ x ∈ U, σ i k x ∈ U) : U = ⊥ ∨ U = ⊤ :=
    eq_bot_or_eq_top_of_isIrreducibleSubrepresentation κ (hB i)
      (fun k => (σ i k).toContinuousLinearMap) (fun _ _ => rfl) U U.closed_of_finiteDimensional h
  refine ⟨hi, ?_⟩
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary π hirr hu
  have ha := isAdmissibleGKModule_of_isHarishChandraModuleOf («H» := π) hadm hHC
  have hle (i : I) : B i ≤ H := by
    rw [harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm]
    let τ := π.toFrechet.linearRepresentation.comp R.maximalCompact.subtype
    let T : Subrepresentation τ := ⟨B i, fun k x hx => by
      change π.action (k : G) x ∈ B i
      exact (congrArg (fun z => z ∈ B i) (hκ k x)).mp ((hB i).2.2.1 k x hx)⟩
    have : FiniteDimensional ℂ T.toSubmodule := inferInstanceAs (FiniteDimensional ℂ (B i))
    exact fun _ hx => Langlands.FiniteVectors.isFiniteVector_of_mem τ T hx
  let j (i : I) : B i →ₗ[ℂ] H := Submodule.inclusion (hle i)
  let p (i : I) : H →ₗ[ℂ] B i := (B i).orthogonalProjectionOnto.toLinearMap ∘ₗ (harishChandraSpace R π.toFrechet).subtype
  have hpj (i : I) (x : B i) : p i (j i x) = x :=
    (B i).orthogonalProjectionOnto_mem_subspace_eq_self x
  have hp0 (i k : I) (hik : i ≠ k) (x : B k) : p i (j k x) = 0 := by
    change (B i).orthogonalProjectionOnto (x : π.Space) = 0
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    exact fun y hy => ho i k hik ⟨y, hy⟩ x
  have hsep (x : H) (hx : ∀ i, p i x = 0) : x = 0 := by
    have h : (show π.Space from x.val) ∈ (⨅ i, (B i)ᗮ : Submodule ℂ π.Space) :=
      (Submodule.mem_iInf (fun i => (B i)ᗮ)).mpr fun i => Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
        (show (B i).orthogonalProjectionOnto (show π.Space from x.val) = 0 from hx i)
    rw [Submodule.iInf_orthogonal, ← Submodule.orthogonal_closure, hd, Submodule.top_orthogonal_eq_bot] at h
    exact Subtype.ext h
  have hj (i : I) (k : K) (x : B i) : j i (σ i k x) = ρ k (j i x) :=
    Subtype.ext ((hκ k x).trans (hHC.1 k (j i x)).symm)
  have hp (i : I) (k : K) (x : H) : p i (ρ k x) = σ i k (p i x) := by
    apply Subtype.ext
    change (B i).starProjection (ρ k x).val = κ k ((B i).starProjection x.val)
    rw [show (ρ k x).val = κ k x.val from (hHC.1 k x).trans (hκ k x.val).symm]
    exact starProjection_map_of_invariant κ (norm_compact_action hu κ hκ) (B i) (hB i).2.2.1 k x.val
  let D := d.comp R.kAlgebra.incl
  have hD : R.IsKTypeDifferential ρ D := ⟨hHC.2.2.2.1, fun γ X => hHC.2.2.2.2.1 γ X⟩
  choose δ hδ hjδ hpδ using fun i => hD.summand (σ i) (j i) (p i) (hpj i) (hj i) (hp i)
  refine ⟨δ, hδ, fun ν => ?_⟩
  have hir (i : I) : IsIrreducibleLieRepresentation (δ i) := by
    have : Nontrivial (B i) := Submodule.nontrivial_iff_ne_bot.mpr (hB i).2.1
    exact (hδ i).irreducible_lie ht (hi i)
  have hr := hasSum_compactCartanBlockRanks ht hΔ ha D σ δ hδ hir j p hpj hp0 hsep hj hjδ hpδ ν
  dsimp only [D] at hr
  rw [R.compactCartanKHighestWeightSpace_restrict ht] at hr
  exact hr

end Langlands.RealReductive.RealReductiveGroup
