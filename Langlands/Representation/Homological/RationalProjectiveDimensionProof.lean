import Langlands.Representation.Homological.LatticeAction
import Langlands.Representation.Homological.RegularResolution
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt

/-! # Uniform finite projective dimension for rational smooth representations -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj Matrix Pointwise
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

universe u v

namespace Langlands.SmoothRep
namespace Flag

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {N : ℕ}

/-- A small nonzero scalar contracts compact sets of matrices and preserves
matrices over the valuation ring. -/
theorem matrixContraction (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (N : ℕ) :
    ∃ t : kˣ, Contracts (Matrix (Fin N) (Fin N) k) t ∧
      Nonempty (StableLattice (Matrix (Fin N) (Fin N) k) t) := by
  obtain ⟨r, hr, hr'⟩ := Valuation.IsNontrivial.exists_lt_one (v := ValuativeRel.valuation k)
  let t := Units.mk0 r hr
  have ht : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) := by
    let := IsTopologicalAddGroup.rightUniformSpace k
    have := isUniformAddGroup_of_addCommGroup (G := k)
    apply Valued.tendsto_zero_pow_of_v_lt_one
    rw [IsValuativeTopology.v_eq_valuation]
    exact hr'
  refine ⟨t, ?_, ?_⟩
  · intro C hC U hU
    have h : ∀ᶠ s : k in 𝓝 0, ∀ B ∈ C, s • B ∈ U := by
      apply hC.eventually_forall_of_forall_eventually
      intro B _
      apply (continuous_smul.tendsto ((0 : k), B)).eventually
      simpa using hU
    filter_upwards [ht.eventually h] with n hn
    intro B hB
    change (↑(t ^ n) : k) • B ∈ U
    rw [Units.val_pow_eq_pow_val]
    exact hn B hB
  · let O := (ValuativeRel.valuation k).integer
    have ho : IsOpen (O : Set k) := Valuation.isOpen_integer
    have hc : IsCompact (O : Set k) := IsNonarchimedeanLocalField.isCompact_closedBall k 1
    refine ⟨⟨(O.matrix (n := Fin N)).toAddSubgroup, ho.matrix, hc.matrix, ?_⟩⟩
    rintro A ⟨B, hB, rfl⟩ i j
    exact O.mul_mem (show r ∈ O from hr'.le) (hB i j)

/-- Use the left action of a closed matrix group on its ambient matrix algebra. -/
theorem closedLinearBound {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [TotallyDisconnectedSpace H]
    (ρ : H →* GL (Fin N) k) (hρ : IsClosedEmbedding ρ) :
    ∃ d : ℕ, ∀ X : SmoothRep.{0,u,max u v} ℂ H, HasProjectiveDimensionLE X d := by
  let E := Matrix (Fin N) (Fin N) k
  let : DistribMulAction H E := DistribMulAction.compHom E ρ
  have : ContinuousSMul H E := by
    constructor
    exact (Units.continuous_val.comp (hρ.continuous.comp continuous_fst)).mul continuous_snd
  have : SMulCommClass H kˣ E := by
    constructor
    intro g s B
    exact mul_smul_comm (s : k) (ρ g : E) B
  have hpair : IsClosedEmbedding fun g : H => (g • (1 : E), g⁻¹ • (1 : E)) := by
    let e := (Homeomorph.refl E).prodCongr (MulOpposite.opHomeomorph (M := E)).symm
    have he : (fun g : H => (g • (1 : E), g⁻¹ • (1 : E))) =
        e ∘ Units.embedProduct E ∘ ρ := by
      funext g
      change ((ρ g : E) * 1, (ρ g⁻¹ : E) * 1) = ((ρ g : E), (((ρ g)⁻¹ : GL (Fin N) k) : E))
      rw [mul_one, mul_one, map_inv]
    rw [he]
    exact e.isClosedEmbedding.comp (Units.isClosedEmbedding_embedProduct.comp hρ)
  obtain ⟨t, ht, ⟨z⟩⟩ := matrixContraction k N
  exact StableLattice.bound.{u,v} ht (1 : E) hpair z

end Flag

/-- The bound comes from the index of a contracted lattice in a matrix algebra. -/
theorem rationalProjectiveDimensionStatement : RationalProjectiveDimensionStatement.{u,v} := by
  intro k _ _ _ _ G hG
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
  have : Smooth G.X.hom := hG.smooth
  have : LocallyOfFiniteType G.X.hom := inferInstance
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup k G
  have : T2Space (rationalPoints G) := rationalPoint_t2Space k G
  have : TotallyDisconnectedSpace (rationalPoints G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField k G.X
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement k G hG.isAffineHom inferInstance
  exact Flag.closedLinearBound.{u,v} ρ.rationalMatrix (ρ.isClosedEmbedding_rationalMatrix hρ)

end Langlands.SmoothRep
