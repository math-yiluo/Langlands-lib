import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Covering.KazhdanPatterson.GenuineCuspidalSupport
import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.Covering.KazhdanPatterson.ParabolicInductionTwist
import Langlands.Representation.Aubert.QuasicuspidalEigenvalue
import Langlands.Representation.Aubert.RefinementCuts
import Langlands.Representation.Classification.SupercuspidalTwist

/-! # Standard Levi cuspidality for covered block shapes and determinant twists -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement refinedParabolic)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (Triple)
open CuspidalSupport.MinimalRefinedJacquet (wholeRefinement)

attribute [local instance] trivialCoefficientAction

universe u uV

variable {r n : ℕ} {I J : Finset (Fin (r - 1))}

/-- The refinement of a covered standard Levi specified by a subset of its roots. -/
def kpLeviRefinementOfSubset (hJI : J ⊆ I) : BlockRefinement (kpRootShape r I) :=
  (Aubert.refinementCutsEquiv (kpRootShape r I)).symm
    ⟨kpRootShape r J, kpRootShape_cuts_subset hJI⟩

@[simp]
theorem flatten_kpLeviRefinementOfSubset (hJI : J ⊆ I) :
    (kpRootShape r I).flatten (kpLeviRefinementOfSubset hJI) = kpRootShape r J :=
  congrArg Subtype.val ((Aubert.refinementCutsEquiv (kpRootShape r I)).apply_symm_apply
    ⟨kpRootShape r J, kpRootShape_cuts_subset hJI⟩)

/-- A proper subset of the Levi roots gives a proper standard parabolic in the block Levi. -/
theorem refinedParabolic_ne_top_of_ssubset {F : Type u} [Field F] (hJI : J ⊂ I) :
    refinedParabolic F (kpRootShape r I) (kpLeviRefinementOfSubset hJI.subset) ≠ ⊤ := by
  intro htop
  have hlt : (kpRootShape r I).cuts.card < (kpRootShape r J).cuts.card := by
    apply Finset.card_lt_card
    rw [kpRootShape_cuts, kpRootShape_cuts]
    exact Finset.compl_ssubset_compl.mpr hJI
  have hw := Aubert.eq_wholeRefinement_of_refinedParabolic_eq_top (kpRootShape r I)
    (kpLeviRefinementOfSubset hJI.subset) htop
  have hlen : (kpRootShape r J).length = (kpRootShape r I).length := by
    rw [← flatten_kpLeviRefinementOfSubset hJI.subset, hw]
    change (∑ _ : Fin (kpRootShape r I).length, (1 : ℕ)) = (kpRootShape r I).length
    simp
  rw [BlockShape.cuts_card, BlockShape.cuts_card, hlen] at hlt
  exact (lt_irrefl _ hlt)

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The quasicuspidality test by refined block shapes implies the normalized Jacquet test on
standard Levi root subsets. Both tests use the same lifted radical. -/
theorem isKPStandardCuspidal_of_isKPLeviQuasicuspidal (I : Finset (Fin (r - 1)))
    (V : letI := D.topology; SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ I))
    (hV : letI := D.topology;
      IsKPLeviQuasicuspidal σ D hn (kpRootShape r I) V.representation) :
    IsKPStandardCuspidal σ D hn I V := by
  let : TopologicalSpace σ.Extension := D.topology
  intro J hJI
  let S := kpLeviRefinementOfSubset hJI.subset
  have hR : kpLeviRefinedRadical σ D hn (kpRootShape r I) S =
      (kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ I) := by
    change kpLeviRefinedRadical σ D hn (kpRootShape r I) (kpLeviRefinementOfSubset hJI.subset) = _
    unfold kpLeviRefinedRadical kpStandardUnipotent kpStandardLevi
    rw [flatten_kpLeviRefinementOfSubset hJI.subset]
  let : Subsingleton (V ⧸ Jacquet.relations V.representation
      (kpLeviRefinedRadical σ D hn (kpRootShape r I) S)) :=
    hV S (refinedParabolic_ne_top_of_ssubset hJI)
  change Subsingleton (Jacquet.Localization.Coinvariants V.representation
    ((kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ I)) 1)
  rw [← hR]
  exact (Submodule.quotEquivOfEq _ _ (Jacquet.Localization.relations_one V.representation _)).injective.subsingleton

/-- The two formulations of cuspidality can be compared after transport from any matching
block shape. -/
theorem isKPStandardCuspidal_of_shape (I : Finset (Fin (r - 1)))
    {B : BlockShape r} (hB : kpRootShape r I = B)
    (V : letI := D.topology; SmoothRep.{0, u, uV} ℂ (leviPreimage B σ))
    (hV : letI := D.topology; IsKPLeviQuasicuspidal σ D hn B V.representation) :
    letI := D.topology
    IsKPStandardCuspidal σ D hn I (SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) V) := by
  subst B
  exact isKPStandardCuspidal_of_isKPLeviQuasicuspidal σ D hn I V hV

/-- Twisting by a real power of the lifted determinant norm preserves quasicuspidality. -/
theorem IsKPQuasicuspidal.realPowerTwist {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V) (hρ : IsKPQuasicuspidal σ D hn ρ) (s : ℝ) :
    IsKPQuasicuspidal σ D hn (twist (kpRealPowerCharacter (projection σ) s) ρ) := by
  intro C hC
  let U := @Triple.U _ _ D.topology (kpParabolicTriple σ D hn C)
  have hU : U ≤ (kpRealPowerCharacter (projection σ) s).ker := by
    intro g hg
    change kpRealPowerCharacter (projection σ) s g = 1
    apply Units.ext
    rw [coe_kpRealPowerCharacter, det_projection_eq_one_of_mem_kpRadical σ D hn C hg]
    simp
  exact (Jacquet.subsingleton_coinvariants_twist_iff _ ρ hU).mpr (hρ C hC)

end Cover

section Segment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (hn : (n : F) ≠ 0)
  {G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {D : ∀ s, LocalSplitData (projection (G s))} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (Δ : KPSegment.{u, u, uV} G D ε)
  (hΔ : letI := (D Δ.rank).topology;
    IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)

include hΔ

/-- Every determinant twist along the segment is quasicuspidal. -/
theorem KPSegment.member_quasicuspidal (i : ℕ) :
    letI := (D Δ.rank).topology
    IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn (Δ.member i).obj.representation := by
  let : TopologicalSpace (G Δ.rank).Extension := (D Δ.rank).topology
  exact IsKPQuasicuspidal.realPowerTwist (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation
    hΔ (Δ.exponent * ((Δ.start : ℝ) + i))

/-- The ascending word of a quasicuspidal segment consists of quasicuspidal blocks. -/
theorem KPSegment.factors_quasicuspidal (i : Fin Δ.shape.length) :
    letI := (D (Δ.shape.size i)).topology
    IsKPQuasicuspidal (G (Δ.shape.size i)) (D (Δ.shape.size i)) hn
      (Δ.factors i).obj.representation :=
  KPSegment.member_quasicuspidal hn Δ hΔ i

end Segment

end Langlands.KazhdanPatterson
