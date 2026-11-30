import Langlands.Representation.Aubert.General.SemidirectInflationInvariants
import Langlands.Representation.Hecke.PseudoRestrictionCompactCompletion
import Langlands.Representation.Smooth.CompactCompletionFixedRepresentation

/-! # Levi invariants of the compact-open completion -/

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace Langlands.Aubert.General.IsSemidirectDecomposition

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)

private theorem completionInvariants_eq (hUP : U ≤ P) (A : SmoothRep.{0, uG, uV} ℂ G) :
    fixedVectors ((CompactCompletion.representation A.representation A.isSmooth).comp P.subtype)
      (U.subgroupOf P) = CompactCompletion.completionFixed A.representation A.isSmooth U := by
  rw [CompactCompletion.completionFixed_eq_fixedVectors]
  ext x
  constructor
  · intro hx u
    exact hx ⟨⟨u.val, hUP u.property⟩, u.property⟩
  · intro hx u
    exact hx ⟨u.val.val, u.property⟩

private def completionLeviComponent (A : SmoothRep.{0, uG, uV} ℂ G) :
    (Hecke.Homomorphism.compactCompletionPullbackFunctor P.subtype ⋙
      h.leviInvariantsFunctor).obj A ≅
    (CompactCompletion.fixedFunctor U M.subtype
      (fun m => h.levi_le_normalizer m.property)).obj A := by
  letI := h.normal
  let ρ : Representation ℂ P (CompactCompletion.completion A.representation A.isSmooth) :=
    (CompactCompletion.representation A.representation A.isSmooth).comp P.subtype
  let e := LinearEquiv.ofEq _ _ (completionInvariants_eq h.unipotent_le A)
  refine Rep.mkIso (Representation.Equiv.mk e (fun m => ?_))
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (e (ρ.quotientToInvariants (U.subgroupOf P) (h.leviQuotientEquiv.symm m) x)).val =
    CompactCompletion.representation A.representation A.isSmooth m.val (e x).val
  rw [h.leviQuotientEquiv_symm_apply]
  rfl

/-- Taking unipotent invariants in the parabolic restriction of the completion
gives the ambient fixed completion with its action by Levi translations. -/
def completionLeviInvariantsIso :
    (Hecke.Homomorphism.compactCompletionPullbackFunctor.{uG, uG, uV} P.subtype ⋙
      h.leviInvariantsFunctor) ≅
    CompactCompletion.fixedFunctor U M.subtype (fun m => h.levi_le_normalizer m.property) :=
  NatIso.ofComponents (h.completionLeviComponent) (by
    intro A B f
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl)

/-- Smooth Levi invariants of the parabolic-smooth completion are the smooth
part of the ambient unipotent-fixed completion. -/
def smoothLeviCompletionInvariantsIso (hp : Continuous h.projection) :
    (Hecke.Homomorphism.smoothCompletionPullbackFunctor.{uG, uG, uV} P.subtype ⋙
      (SmoothRep.toRep ⋙ (h.leviInvariantsFunctor ⋙ SmoothRep.smoothPartFunctor ℂ M))) ≅
    CompactCompletion.fixedFunctor U M.subtype (fun m => h.levi_le_normalizer m.property) ⋙
      SmoothRep.smoothPartFunctor ℂ M :=
  (Functor.associator _ _ _).trans
    ((Functor.isoWhiskerLeft _ (h.smoothLeviInvariantsIso hp)).trans
      ((Functor.associator _ _ _).symm.trans
        (Functor.isoWhiskerRight h.completionLeviInvariantsIso (SmoothRep.smoothPartFunctor ℂ M))))

end Langlands.Aubert.General.IsSemidirectDecomposition
