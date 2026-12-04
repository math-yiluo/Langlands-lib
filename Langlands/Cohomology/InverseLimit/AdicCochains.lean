import Langlands.Cohomology.InverseLimit.FiniteTermHomology
import Langlands.Cohomology.DivisibleSystem.HarrisLatticeLimit

/-! # Cohomology of complete cochains and their finite reductions -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Cohomology.DivisibleSystem

variable {R : Type u} [CommRing R] (ℓ : ℕ)

/-- The projections from a complete module exhibit it as the inverse limit of its reductions. -/
def isLimitReductionConeModule {M : ModuleCat.{u} R}
    (hM : IsAdicComplete (Ideal.span {(ℓ : R)}) M) : IsLimit (reductionCone ℓ M) := by
  let N := (Rep.trivialFunctor R PUnit.{u + 1}).obj M
  haveI : PreservesLimitsOfSize.{0, 0} (forget₂ (Rep.{u} R PUnit.{u + 1}) (ModuleCat.{u} R)) :=
    preservesSmallestLimits_of_preservesLimits _
  exact isLimitReductionConeMap (F := forget₂ (Rep.{u} R PUnit.{u + 1}) (ModuleCat.{u} R))
    (isLimitReductionCone ℓ (L := N) hM)

variable {I : Type*} {c : ComplexShape I} (K : HomologicalComplex (ModuleCat.{u} R) c)

/-- The reductions of a degreewise complete complex have the original complex as their limit. -/
def isLimitReductionConeComplex
    (hK : ∀ q : I, IsAdicComplete (Ideal.span {(ℓ : R)}) (K.X q)) :
    IsLimit (reductionCone ℓ K) := by
  apply HomologicalComplex.isLimitOfEval
  intro q
  let F := HomologicalComplex.eval (ModuleCat.{u} R) c q
  have h := isLimitReductionConeModule ℓ (hK q)
  exact (IsLimit.postcomposeHomEquiv (reductionTowerCompIso ℓ F K) _)
    (h.ofIsoLimit (mapReductionConeIso ℓ F K).symm)

/-- The inverse limit of homology of the reductions is the homology of the complete complex,
when the reduction modules in every degree are finite. -/
def reductionCohomologyLimitIso
    (hcomplete : ∀ q : I, IsAdicComplete (Ideal.span {(ℓ : R)}) (K.X q))
    (hfinite : ∀ (r : ℕ) (q : I), Finite ((reductionTower ℓ (K.X q)).obj (op r))) (i : I) :
    limit (reductionTower ℓ K ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} R) c i) ≅
      K.homology i := by
  let L := reductionTower ℓ K
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) c i
  have hf (r : ℕᵒᵖ) (q : I) : Finite ((L.obj r).X q) := by
    let e := reductionCompIso ℓ (HomologicalComplex.eval (ModuleCat.{u} R) c q) K r.unop
    have : Finite ((reductionTower ℓ ((HomologicalComplex.eval (ModuleCat.{u} R) c q).obj K)).obj
        (op r.unop)) := hfinite r.unop q
    exact Finite.of_injective e.hom ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)
  have := isIso_limit_post_homology_of_finite_terms L i (fun r => hf r _) (fun r => hf r i)
  exact (asIso (limit.post L H)).symm ≪≫ H.mapIso
    ((limit.isLimit L).conePointUniqueUpToIso (isLimitReductionConeComplex ℓ K hcomplete))

end Langlands.Cohomology.DivisibleSystem
