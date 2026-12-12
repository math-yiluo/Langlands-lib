import Langlands.Covering.KazhdanPatterson.KPEisensteinCenterCharacterKFinite
import Langlands.Covering.KazhdanPatterson.KPEisensteinCenterCharacterReduction
import Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationKFinite
import Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation
import Langlands.Covering.CentralCoverUniformGrowthTaylor

/-!
# Proof of the infinitesimal character on compact-finite Kazhdan–Patterson sections

The center character of the flat inducing family is also the center character of the
continued Eisenstein series of every section finite under the archimedean compact subgroup.
The Fréchet continuation for such a section permits propagation of the eigen-identity from
the convergence chamber to the scalar holomorphy domain.
-/

noncomputable section

universe u w

open CategoryTheory
open Langlands.Covering.GenuineAutomorphic Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

/-- The compact-finite Fréchet continuation and the Taylor coefficient theorem for spaces
of uniform moderate growth propagate the flat-family infinitesimal character to `U`. -/
theorem kpEisensteinCenterCharacterKFinite : KPEisensteinCenterCharacterKFiniteStatement.{u, w} := by
  have hcontinuation : KPCoverFrechetContinuationKFiniteStatement.{u, w} :=
    kpCoverFrechetContinuationKFiniteReduction
      Covering.CentralCover.coverEisensteinMeromorphicContinuation.{u, max u w}
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hchar hexp
  let := D.adelicTopology
  have : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  choose χ hχ _hflat hser using fun z : ArchimedeanGL.EnvelopingCenter K r =>
    exists_differentiable_kpEisensteinSeries_centerInclusion D c hOpen hπ hA σ hσ hchar hexp z
  intro Eis U hDom hMer z
  refine ⟨χ z, hχ z, fun f hf hfK => ?_⟩
  obtain ⟨N, rho, hN, hrho, -⟩ := exists_kpMatrixEmbedding K r
  have hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r)
    (CommRingCat.of K)
  have hcalc := Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth K
    (kpLinearScheme K r) hsmooth
  have hfr :=
    hcontinuation K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hDom hMer f hf hfK
      rho hN hrho hsmooth hcalc
  refine envelopingDerivative_eq_of_frechet (kpNumberFieldAdelicProjection D) hsmooth hcalc rho
    (kpCoverRationalLift D σ) hN hrho Covering.CentralCover.coverUniformGrowthTaylor
    (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)
    (kpCoverProjection_isCoveringMap D hOpen hπ) (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
    (fun ν => Eis ν f) U (hMer f hf) hfr _ (hχ z) (isOpen_setOf_isKPEisensteinDominant l)
    (nonempty_setOf_isKPEisensteinDominant l) ?_
  intro ν hν _
  rw [hDom ν hν f hf _ (isFlatBorelFamily_flatBorelFamily _ f), hser z ν hν f hf]
  rfl

end Langlands.KazhdanPatterson
