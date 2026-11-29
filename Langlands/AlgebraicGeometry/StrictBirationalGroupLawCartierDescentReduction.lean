import Langlands.AlgebraicGeometry.BirationalGroupLawEffectiveOpen
import Langlands.AlgebraicGeometry.BirationalGroupLawSolutionUniquenessProof
import Langlands.AlgebraicGeometry.StrictBirationalGroupLawSolutionDescentStatement
import Langlands.CommutativeAlgebra.SeparableStrictHenselianDvrExtension
import Langlands.GroupScheme.Descent.DvrCartierComplementAmpleStatement
import Langlands.GroupScheme.Descent.DvrInvariantCartierComplement
import Langlands.GroupScheme.Descent.DvrInvariantAffineOpen
import Langlands.GroupScheme.Descent.InvariantCartierLineBundle

/-! # Descent of strict birational group-law solutions from Cartier complement ampleness -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme.Descent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AlgebraicGeometry

/-- Ampleness of Cartier complements over strictly Henselian DVRs suffices to descend
solutions of strict birational group laws. -/
theorem strictBirationalGroupLawSolutionDescent_of_cartierComplementAmple
    (hample : DvrCartierComplementAmpleStatement.{u}) :
    StrictBirationalGroupLawSolutionDescentStatement.{u} := by
  intro hH
  unfold StrictBirationalGroupLawSolutionStatement
  intro R _ _ _ X f hsm hse hlft hqc hsu m X₀ hX₀ hstrict
  obtain ⟨R', _, _, _, _, _, _, _, hsep⟩ :=
    Langlands.CommutativeAlgebra.separableStrictHenselianDvrExtension R
  let : Algebra (FractionRing R) (FractionRing R') := FractionRing.liftAlgebra R _
  have : Algebra.IsSeparable (FractionRing R) (FractionRing R') := hsep
  let p : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R) :=
    Spec.algebraMap R R'
  have hp : Flat p ∧ Surjective p :=
    (flat_and_surjective_SpecMap_iff _).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr
      inferInstance)
  have : Flat p := hp.1
  have : Surjective p := hp.2
  have hstrict' := hstrict.baseChange (IsPullback.of_hasPullback f p)
  have hX₀' := FibreGenerizationDense.of_isPullback (IsPullback.of_hasPullback f p) hX₀
  obtain ⟨σ, hσ⟩ := hH R' (pullback f p) (pullback.snd f p) inferInstance inferInstance
    inferInstance inferInstance inferInstance _ _ hX₀' hstrict'
  let hU := birationalGroupLawSolutionUniqueness.{u}
  let D := DescentDatumConstruction.descentDatum p hU hsm hse hlft hqc hsu σ hσ
  have ha : (σ.baseChange (DescentDatumConstruction.H₁ p)).Agrees
      (σ.baseChange (DescentDatumConstruction.H₂ p)) D.overlap :=
    DescentDatumConstruction.overlapIso_agrees p hU hsm hse hlft hqc hsu σ
  obtain ⟨W, hW, ⟨Q⟩⟩ := SolutionDescent.exists_fibreDense_effectiveSolutionOpen p σ hσ ha
  let G := σ.group
  have : Smooth G.X.hom := σ.smooth
  have : IsSeparated G.X.hom := σ.isSeparated
  have : QuasiCompact G.X.hom := σ.quasiCompact
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsNoetherian G.X.left := {}
  obtain ⟨V, _, hVa, hV, ⟨QV⟩⟩ := Q.exists_fibreDense_affineOpen (injective_of_surjective_dvrSpec p)
  have hVd : FibreGenerizationDense G.X.hom (V : Set G.X.left) := by
    intro x
    obtain ⟨y, hy, hbase, hyx⟩ := hW x
    obtain ⟨z, hz, hzbase, hzy⟩ := hV (⟨y, hy⟩ : W.toScheme)
    exact ⟨W.ι z, hz, hzbase.trans hbase, (hzy.map W.ι.continuous).trans hyx⟩
  obtain ⟨Z, hZv, hZi⟩ := D.exists_invariantCartierComplement QV.invariant hVa hVd
  let L := D.equivariantCartierLineBundle Z hZi
  have hL : L.bundle.IsAmple :=
    hample R' G σ.smooth σ.isSeparated σ.quasiCompact V Z hVa hVd hZv
  obtain ⟨s, hs₁, hs₂, hs₃, hs₄⟩ := D.exists_fpqcSolution_of_equivariant_ample
    L hL σ.smooth σ.isSeparated σ.locallyOfFiniteType σ.quasiCompact
  exact ⟨SolutionDescent.solution p σ hσ s ha hX₀ hs₁ hs₂ hs₃ hs₄, rfl⟩

end Langlands.AlgebraicGeometry
