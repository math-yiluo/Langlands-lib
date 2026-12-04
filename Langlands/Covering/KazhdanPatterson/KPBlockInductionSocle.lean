import Langlands.Covering.KazhdanPatterson.KPParabolicReciprocity
import Langlands.Representation.Classification.ExactImageEndpoints
import Langlands.Representation.Classification.SegmentHeadSupportStep

/-! # The multiplicity-one Jacquet test for the socle of a genuine block induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

section Covered

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)

set_option maxHeartbeats 800000 in
/-- A finite-length nonzero normalized induction of a genuine irreducible
Levi representation has an irreducible socle of multiplicity one if the
inducing representation occurs once in its normalized Jacquet module. -/
theorem kpInduced_exists_irreducibleSocle_of_jacquetMultiplicity_one
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hτ : letI := D.topology; τ.obj.IsIrreducible)
    (hfin : letI := D.topology;
      ((kpNormalizedInduction σ D hn ε B).obj τ).obj.HasFiniteLength)
    (hnz : letI := D.topology;
      Nontrivial ((kpNormalizedInduction σ D hn ε B).obj τ).obj)
    (hcount : letI := D.topology;
      HasJordanHolderMultiplicity
        ((kpNormalizedJacquet σ D hn ε B).obj ((kpNormalizedInduction σ D hn ε B).obj τ)).obj.obj
        τ.obj.obj 1) :
    letI := D.topology
    let V := (kpNormalizedInduction σ D hn ε B).obj τ
    ∃ Z : KPGenuineSmoothRep.{u, u} σ D.topology ε,
      IsIrreducibleSocle V.obj.representation Z.obj.representation ∧
        HasJordanHolderMultiplicity V.obj.obj Z.obj.obj 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let V := (kpNormalizedInduction σ D hn ε B).obj τ
  let J := kpNormalizedJacquetSmoothFunctor.{u, u} σ D hn B
  let : Nontrivial V.obj := hnz
  obtain ⟨Z, hZ, j, hj⟩ :=
    Classification.SegmentHeadSupport.exists_irreducible_subrepresentation hfin
  let z : KPGenuineSmoothRep.{u, u} σ D.topology ε :=
    ⟨Z, GenuineSmoothRep.property_of_injective (inl σ) ε j hj V.property⟩
  refine ⟨z, Classification.isIrreducibleSocle_of_exactImage J
    (kpNormalizedJacquetSmoothFunctor_exact σ D hn B) hfin hτ hcount ?_ hZ j hj⟩
  intro X hX i hi
  let x : KPGenuineSmoothRep.{u, u} σ D.topology ε :=
    ⟨X, GenuineSmoothRep.property_of_injective (inl σ) ε i hi V.property⟩
  obtain ⟨q, hq⟩ := kpNormalizedJacquet_hasInducingQuotient σ D hn B ε x τ hX hτ
    (SmoothRep.hom i) hi
  exact SmoothRep.isSubquotient_iff_exists.mpr ⟨J.obj X, 𝟙 _, q, Function.injective_id, hq⟩

end Covered

end Langlands.KazhdanPatterson
