import Langlands.Endoscopy.Cover.RealKernel
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-! # The component group of the real pseudo-fundamental group -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open ProfiniteGrp

universe u

/-- Projection to the component group, composed with the period map. -/
def periodComponents {A K : Type u} [CommGroup A] [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] (f : A →* K) : A →* K ⧸ Subgroup.connectedComponentOfOne K :=
  (QuotientGroup.mk' _).comp f

/-- The map induced by periods identifies the inverse limit over all finite
    quotients with the component group by a unique topological isomorphism. -/
def CompletesPeriods {A K : Type u} [CommGroup A] [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] (f : A →* K) : Prop :=
  ∃! e : ProfiniteCompletion.completion (GrpCat.of A) ≃ₜ* K ⧸ Subgroup.connectedComponentOfOne K,
    ∀ a, e (ProfiniteCompletion.etaFn (GrpCat.of A) a) = periodComponents f a

/-- Kaletha, Proposition 2.9.1. Finite generation is only needed for the
    injectivity assertion on the discrete group. -/
def RealComponentsStatement : Prop :=
  ∀ {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [AddCommGroup M]
    (c : RealConjugation Γ) (ρ : Representation ℤ Γ M),
    CompletesPeriods (realEmbedding c ρ) ∧
    (Module.Finite ℤ M → Function.Injective (periodComponents (realEmbedding c ρ)))

end Langlands.Endoscopy.Cover
