import Langlands.Representation.RealReductive.CuspidalStagesEquivalence
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-! # The direct sum of pair modules for induction in stages -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean.HarishChandraPair

universe u v w z t

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- Smooth compact-finite vectors with the natural compact and infinitesimal actions. -/
def hilbertPairModule (π : HilbertRepresentation.{v,w} G) :
    ModuleRep.{v,u,w} R.harishChandraPair where
  Space := harishChandraSpace R π.toFrechet
  groupAction := harishChandraKAction R π.toFrechet
  lieAction := harishChandraLieAction R π.toFrechet
  isGKModule := (isHarishChandraModuleOf_harishChandra R π.toFrechet).2.2

theorem isHarishChandraModel_hilbertPairModule (π : HilbertRepresentation.{v,w} G) :
    R.IsHarishChandraModel π.toFrechet (hilbertPairModule R π) :=
  ⟨_, _, isHarishChandraModuleOf_harishChandra R π.toFrechet, LinearEquiv.refl ℂ _,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Isometric intertwining embeddings whose images form a finite orthogonal decomposition
induce an algebraic direct sum for the Harish-Chandra pair. -/
theorem isPairModuleDirectSum_of_orthogonal {ι : Type t} [Fintype ι]
    {π : HilbertRepresentation.{v,w} G} {τ : ι → HilbertRepresentation.{v,z} G}
    (e : ∀ k, (τ k).Space →ₗᵢ[ℂ] π.Space)
    (he : ∀ k g x, e k ((τ k).action g x) = π.action g (e k x))
    (ho : ∀ k k', k ≠ k' → ∀ x y, inner ℂ (e k x) (e k' y) = 0)
    (hs : (⨆ k, LinearMap.range (e k).toLinearMap) = ⊤) :
    IsPairModuleDirectSum (hilbertPairModule R π) (fun k => hilbertPairModule R (τ k)) := by
  refine ⟨fun k => harishChandraSpaceMap R (π₁ := τ k) (π₂ := π)
    (e k).toContinuousLinearMap (he k), ?_,
    (orthogonalSumHarishChandraEquiv R (π := π) (τ := τ) e he ho hs).bijective⟩
  intro k
  exact ⟨fun g x => Subtype.ext (he k g x.val),
    harishChandraSpaceMap_lie R (π₁ := τ k) (π₂ := π) (e k).toContinuousLinearMap (he k)
      (isHarishChandraModuleOf_harishChandra R (τ k).toFrechet)
      (isHarishChandraModuleOf_harishChandra R π.toFrechet)⟩

variable {R} {P : ParabolicPair R} {δ : HilbertRepresentation.{v,max v w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual} {d : CuspidalInductionStages P δ ν}

/-- The principal series is the algebraic sum of the outer inductions on
passing to smooth compact-finite vectors. -/
theorem CuspidalInductionSummands.isPairModuleDirectSum (S : CuspidalInductionSummands d) :
    IsPairModuleDirectSum
      (hilbertPairModule R (d.fullParabolic.normalizedInduction d.onFull d.fullExponent))
      (fun i => hilbertPairModule R (S.induce i)) := by
  obtain ⟨e, he, ho, hs⟩ := S.exists_induced_embeddings
  exact isPairModuleDirectSum_of_orthogonal R (τ := S.induce)
    (π := d.fullParabolic.normalizedInduction d.onFull d.fullExponent) e he ho hs

end Langlands.RealReductive
