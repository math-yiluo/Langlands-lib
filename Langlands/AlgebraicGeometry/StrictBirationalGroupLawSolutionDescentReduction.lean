import Langlands.AlgebraicGeometry.BirationalGroupLawSolutionDescent
import Langlands.AlgebraicGeometry.StrictBirationalGroupLawSolutionDescentStatement
import Langlands.CommutativeAlgebra.StrictHenselianDvrExtension
import Langlands.GroupScheme.Descent.DvrSmoothEffectivityStatement

/-! # Descent of solutions of strict birational group laws: reduction to uniqueness and
effectivity -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- The uniqueness of solutions of birational group laws (BLR 5.1/3) and the effective descent
of smooth separated group schemes of finite type along faithfully flat extensions of discrete
valuation rings (BLR 6.5/1) imply the descent of solutions of strict birational group laws from
strictly henselian discrete valuation rings (BLR 6.5/2), in a fixed universe `u`. -/
def StrictBirationalGroupLawSolutionDescentReductionStatement : Prop :=
  BirationalGroupLawSolutionUniquenessStatement.{u} →
    GroupScheme.Descent.DvrSmoothGroupSchemeDescentStatement.{u} →
      StrictBirationalGroupLawSolutionDescentStatement.{u}

theorem strictBirationalGroupLawSolutionDescentReduction :
    StrictBirationalGroupLawSolutionDescentReductionStatement.{u} := by
  intro hU hE hH
  unfold StrictBirationalGroupLawSolutionStatement
  intro R _ _ _ X f hsm hse hlft hqc hsu m X₀ hX₀ hstrict
  obtain ⟨R', _, _, _, _, _, _, _⟩ := Langlands.CommutativeAlgebra.strictHenselianDvrExtension R
  let p : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R R'))
  have hp : Flat p ∧ Surjective p :=
    (flat_and_surjective_SpecMap_iff _).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr
      inferInstance)
  have : Flat p := hp.1
  have : Surjective p := hp.2
  have hstrict' := hstrict.baseChange (IsPullback.of_hasPullback f p)
  have hX₀' := FibreGenerizationDense.of_isPullback (IsPullback.of_hasPullback f p) hX₀
  obtain ⟨σ, hσ⟩ := hH R' (pullback f p) (pullback.snd f p) inferInstance inferInstance
    inferInstance inferInstance inferInstance _ _ hX₀' hstrict'
  obtain ⟨s, hs₁, hs₂, hs₃, hs₄⟩ := hE R R' σ.group σ.smooth σ.isSeparated
    σ.locallyOfFiniteType σ.quasiCompact
    (DescentDatumConstruction.descentDatum p hU hsm hse hlft hqc hsu σ hσ)
  exact ⟨SolutionDescent.solution p σ hσ s
    (DescentDatumConstruction.overlapIso_agrees p hU hsm hse hlft hqc hsu σ) hX₀ hs₁ hs₂ hs₃ hs₄,
    rfl⟩

end Langlands.AlgebraicGeometry
