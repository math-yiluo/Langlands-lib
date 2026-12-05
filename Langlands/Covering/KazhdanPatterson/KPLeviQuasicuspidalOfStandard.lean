import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality

/-! # Refinement quasicuspidality from standard cuspidality on covered standard Levis -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement refinedParabolic)
open NormalizedTwoCocycle.Extension (projection)
open CuspidalSupport.MinimalRefinedJacquet (wholeRefinement)

attribute [local instance] trivialCoefficientAction

universe u uV

section Roots

variable {r : ℕ} {I : Finset (Fin (r - 1))}

/-- The Levi root subset of the shape obtained by flattening a refinement of the block shape of
the root subset `I`. It is inverse to `kpLeviRefinementOfSubset`. -/
def kpLeviRefinementRoots (S : BlockRefinement (kpRootShape r I)) : Finset (Fin (r - 1)) :=
  BlockShape.leviRootSubsetEquiv r ((kpRootShape r I).flatten S)

@[simp]
theorem kpRootShape_kpLeviRefinementRoots (S : BlockRefinement (kpRootShape r I)) :
    kpRootShape r (kpLeviRefinementRoots S) = (kpRootShape r I).flatten S :=
  kpRootShape_leviRootSubsetEquiv r _

theorem kpLeviRefinementRoots_subset (S : BlockRefinement (kpRootShape r I)) :
    kpLeviRefinementRoots S ⊆ I := by
  have h := Aubert.cuts_subset_flatten (kpRootShape r I) S
  rw [← kpRootShape_kpLeviRefinementRoots S, kpRootShape_cuts, kpRootShape_cuts] at h
  exact Finset.compl_subset_compl.mp h

@[simp]
theorem kpLeviRefinementOfSubset_kpLeviRefinementRoots (S : BlockRefinement (kpRootShape r I)) :
    kpLeviRefinementOfSubset (kpLeviRefinementRoots_subset S) = S := by
  apply Aubert.flatten_refinement_injective (kpRootShape r I)
  rw [flatten_kpLeviRefinementOfSubset, kpRootShape_kpLeviRefinementRoots]

/-- Flattening the refinement with one inner block per outer block returns the outer shape. -/
theorem flatten_wholeRefinement (B : BlockShape r) : B.flatten (wholeRefinement B) = B := by
  apply BlockShape.cuts_injective
  symm
  apply Finset.eq_of_subset_of_card_le (Aubert.cuts_subset_flatten B _)
  have hlen : (B.flatten (wholeRefinement B)).length = B.length := by
    change (∑ _ : Fin B.length, (1 : ℕ)) = B.length
    simp
  rw [BlockShape.cuts_card, BlockShape.cuts_card, hlen]

/-- A refinement whose refined parabolic is proper has a proper subset of the Levi roots. -/
theorem kpLeviRefinementRoots_ssubset {F : Type u} [Field F]
    (S : BlockRefinement (kpRootShape r I))
    (hS : refinedParabolic F (kpRootShape r I) S ≠ ⊤) :
    kpLeviRefinementRoots S ⊂ I := by
  refine (kpLeviRefinementRoots_subset S).ssubset_of_ne fun h => hS ?_
  have hS' : S = wholeRefinement (kpRootShape r I) := by
    apply Aubert.flatten_refinement_injective (kpRootShape r I)
    rw [flatten_wholeRefinement, ← kpRootShape_kpLeviRefinementRoots S, h]
  rw [hS']
  exact Aubert.wholeRefinement_refinedParabolic_eq_top _

end Roots

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The normalized Jacquet test on standard Levi root subsets implies the quasicuspidality test
by refined block shapes. Every refinement with a proper refined parabolic comes from a proper
subset of the Levi roots, and both tests use the same lifted radical. -/
theorem isKPLeviQuasicuspidal_of_isKPStandardCuspidal (I : Finset (Fin (r - 1)))
    (V : letI := D.topology; SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ I))
    (hV : IsKPStandardCuspidal σ D hn I V) :
    letI := D.topology
    IsKPLeviQuasicuspidal σ D hn (kpRootShape r I) V.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  intro S hS
  have hJI := kpLeviRefinementRoots_ssubset S hS
  rw [← kpLeviRefinementOfSubset_kpLeviRefinementRoots S]
  have hR : kpLeviRefinedRadical σ D hn (kpRootShape r I)
      (kpLeviRefinementOfSubset (kpLeviRefinementRoots_subset S)) =
      (kpStandardUnipotent σ D hn (kpLeviRefinementRoots S)).subgroupOf (kpStandardLevi σ I) := by
    unfold kpLeviRefinedRadical kpStandardUnipotent kpStandardLevi
    rw [flatten_kpLeviRefinementOfSubset (kpLeviRefinementRoots_subset S)]
  rw [hR]
  have h0 : Subsingleton (Jacquet.Localization.Coinvariants V.representation
      ((kpStandardUnipotent σ D hn (kpLeviRefinementRoots S)).subgroupOf
        (kpStandardLevi σ I)) 1) :=
    hV _ hJI
  exact (Submodule.quotEquivOfEq _ _
    (Jacquet.Localization.relations_one V.representation _)).symm.injective.subsingleton

/-- Standard cuspidality of the transport to the covered standard Levi of a root subset gives
quasicuspidality on the covered Levi of any matching block shape. -/
theorem isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape (I : Finset (Fin (r - 1)))
    {B : BlockShape r} (hB : kpRootShape r I = B)
    (V : letI := D.topology; SmoothRep.{0, u, uV} ℂ (leviPreimage B σ))
    (hV : letI := D.topology;
      IsKPStandardCuspidal σ D hn I (SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) V)) :
    letI := D.topology
    IsKPLeviQuasicuspidal σ D hn B V.representation := by
  subst B
  exact isKPLeviQuasicuspidal_of_isKPStandardCuspidal σ D hn I V hV

/-- On a covered Levi of a matching block shape, quasicuspidality by refined block shapes is
equivalent to standard cuspidality of the transport to the covered standard Levi. -/
theorem isKPStandardCuspidal_shape_iff (I : Finset (Fin (r - 1)))
    {B : BlockShape r} (hB : kpRootShape r I = B)
    (V : letI := D.topology; SmoothRep.{0, u, uV} ℂ (leviPreimage B σ)) :
    (letI := D.topology;
      IsKPStandardCuspidal σ D hn I (SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) V)) ↔
      (letI := D.topology; IsKPLeviQuasicuspidal σ D hn B V.representation) :=
  ⟨isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape σ D hn I hB V,
    isKPStandardCuspidal_of_shape σ D hn I hB V⟩

end Cover

end Langlands.KazhdanPatterson
