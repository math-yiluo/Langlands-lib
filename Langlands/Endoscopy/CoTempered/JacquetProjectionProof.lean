import Langlands.Endoscopy.CoTempered.JacquetProjection
import Langlands.Representation.Category.FiniteLengthHelpers

/-! # An irreducible quotient in the ordered Jacquet module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR.NegativePacking
open Aubert.General FrobeniusAdjunction SmoothRep SmoothRep.IrreducibleGrothendieckProof
open VirtualRepresentation CategoryTheory
open scoped Classical
universe g r w

private theorem quotient_of_multiple {H : Type g} [Group H] [TopologicalSpace H]
    (Q : FiniteLengthObject.{0,g,r} ℂ H) (τ : SmoothRep.{0,g,r} ℂ H) (ht : τ.IsIrreducible)
    {n : ℕ} (hn : 0 < n) (he : compositionFactors Q = n • generator (irreducibleIsoClass τ ht)) :
    ∃ f : Q.val.representation.IntertwiningMap τ.representation, f ≠ 0 := by
  have h : 1 ≤ ClassCount.count (fun _ => True) Q := by
    unfold ClassCount.count
    rw [he,generator,Finsupp.smul_single]
    simpa [Finsupp.sum_single_index] using (show (1 : ℤ) ≤ n by omega)
  have := ClassCount.nontrivial_of_one_le_count _ _ h
  obtain ⟨C,hC,q,hq⟩ := Langlands.Classification.SegmentHeadSupport.exists_irreducible_quotient Q.property
  have le := ClassCount.coeff_le_of_surjective Q ⟨C,hasFiniteLength_of_isIrreducible hC⟩
    (SmoothRep.hom q) hq (irreducibleIsoClass C hC)
  rw [compositionFactors_irreducible C hC,he] at le
  have eq : irreducibleIsoClass C hC = irreducibleIsoClass τ ht := by
    by_contra ne
    simp [generator,ne] at le
  obtain ⟨e⟩ := (irreducibleIsoClass_eq_iff_nonempty_equiv hC ht).mp eq
  have : C.representation.IsIrreducible := hC
  have := CuspidalSupport.nontrivial_of_isIrreducible C.representation
  obtain ⟨v,hv⟩ := exists_ne (0 : C)
  obtain ⟨x,rfl⟩ := hq v
  refine ⟨e.toIntertwiningMap.comp (SmoothRep.hom q),fun h0 => hv (e.injective ?_)⟩
  rw [map_zero]
  exact DFunLike.congr_fun h0 x

theorem jacquetProjection : JacquetProjectionStatement.{g,r,w} := by
  intro G inst W π word z D I n hn hw
  have he : compositionFactors I.Q = n • generator (irreducibleIsoClass I.τ I.simple) := by
    refine I.factors.trans ((congrArg I.read hw).trans ?_)
    rw [← I.last,← map_smul]
    simp [Finsupp.smul_single]
  obtain ⟨q,hq⟩ := quotient_of_multiple I.Q I.τ I.simple hn he
  have nz : q.comp I.proj ≠ 0 := by
    intro h
    apply hq
    ext y
    obtain ⟨x,rfl⟩ := I.onto y
    exact DFunLike.congr_fun h x
  let f := (homIntertwiningEquiv ((jacquetFunctor I.split I.closed).obj (G.model π)) I.τ).symm
  let F := (FrobeniusAdjunction.normalizedFrobeniusEquiv I.split I.closed I.modulus (G.model π) I.τ).symm
  let g := homIntertwiningEquiv (G.model π) ((normalizedInductionFunctor I.split I.closed).obj I.τ)
  exact Occurs.transport (π := π) ⟨g (F (f (q.comp I.proj))),
    (g.map_ne_zero_iff).mpr ((F.map_ne_zero_iff).mpr ((f.map_ne_zero_iff).mpr nz))⟩ I.stages

end Langlands.Endoscopy.CoTempered
