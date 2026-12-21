import Langlands.Representation.Aubert.ActualFixedFactorVector
import Langlands.Representation.Aubert.General.AlternatingConstituentExtractionProof
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Representation.Smooth.ConstituentSupport

/-! # Detecting a summand of a transported alternating class -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.AubertLevi

open Aubert.General SmoothRep SmoothRep.IrreducibleGrothendieckProof
open SmoothRep.IrreducibleOperator SmoothRep.FiniteLengthGrothendieckGroup

universe u v w

variable {G L : Type u} [Group G] [TopologicalSpace G] [Group L] [TopologicalSpace L]

/-- For the class of an actual object the coefficient detects precisely the
subquotients, by positivity of the composition multiplicity. -/
theorem coeff_ne_zero_iff (A Y : SmoothRep.{0,u,v} ℂ L) (hA : A.HasFiniteLength)
    (hi : Y.IsIrreducible) :
    ((Finsupp.lapply (irreducibleIsoClass Y hi)).comp factorMap) (ofRepresentation A hA) ≠ 0 ↔
      IsSubquotient Y A := by
  rw [LinearMap.comp_apply, Finsupp.lapply_apply, factorMap_ofRepresentation,
    ← Finsupp.mem_support_iff]
  exact mem_support_compositionFactors_iff_isSubquotient ⟨A,hA⟩ Y hi

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {ι : Type w} [Fintype ι] (P M U : Finset ι → Subgroup G)
  (h : ∀ I, IsSemidirectDecomposition (P I) (M I) (U I))
  (hU : ∀ I, IsClosed (U I : Set G))
  (hfl : ∀ I, ParabolicFiniteLength.{u,max u v} (h I) (hU I))

/-- An irreducible constituent on the transported side pulls back to a constituent
of an induction-Jacquet term on a simple constituent of the input. -/
theorem detect_term (e : L ≃ₜ* G) (A : SmoothRep.{0,u,max u v} ℂ L)
    (B : SmoothRep.{0,u,max u v} ℂ G) (hA : A.HasFiniteLength) (hB : B.HasFiniteLength)
    (z : ℤ) (he : ofRepresentation A hA = z • FiniteLengthGrothendieckGroup.pullback e
      (alternatingOperator.{w,u,v} P M U h hU hfl (ofRepresentation B hB)))
    (Y : SmoothRep.{0,u,max u v} ℂ L) (hi : Y.IsIrreducible) (hy : IsSubquotient Y A) :
    ∃ X : SmoothRep.{0,u,max u v} ℂ G, X.IsIrreducible ∧ IsSubquotient X B ∧
      ∃ I, IsSubquotient (SmoothRep.pullback e.symm Y) ((inductionJacquetFunctor.{u,v} (h I) (hU I)).obj X) := by
  classical
  let D := alternatingOperator.{w,u,v} P M U h hU hfl
  let Y' := SmoothRep.pullback e.symm Y
  have hi' : Y'.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff Y.representation e.symm).mpr hi
  have hA' : (SmoothRep.pullback e.symm A).HasFiniteLength :=
    pullbackFunctor_preservesFiniteLength e.symm A hA
  have hc := (coeff_ne_zero_iff _ Y' hA' hi').mpr (hy.pullback e.symm)
  have hp : ofRepresentation _ hA' = z • D (ofRepresentation _ hB) := by
    rw [← pullback_ofRepresentation e.symm A hA hA', he, map_smul,
      ← LinearMap.comp_apply, pullback_symm_comp, LinearMap.id_apply]
  rw [hp, map_smul] at hc
  apply alternatingConstituentExtraction.{w,u,v} P M U h hU hfl B hB Y' hi'
  intro hz
  exact hc ((congrArg (fun x : ℤ => z • x) hz).trans (smul_zero _))

end Langlands.Endoscopy.CoTempered.AubertLevi
