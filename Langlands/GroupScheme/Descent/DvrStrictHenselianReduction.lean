import Langlands.GroupScheme.Descent.DvrSmoothEffectivityStatement
import Langlands.GroupScheme.Descent.FpqcReverseRefinement
import Langlands.CommutativeAlgebra.SeparableStrictHenselianDvrExtension

/-! # Reduction of DVR descent of smooth group schemes to strictly Henselian covers -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.GroupScheme.Descent

/-- The spectrum map of a faithfully flat algebra is flat, quasi-compact and surjective. -/
theorem flat_quasiCompact_surjective_specMap_algebraMap (R R' : Type u) [CommRing R]
    [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R'] :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ∧
      QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
  obtain ⟨h₁, h₂⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R R'))).2
    (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
  exact ⟨h₁, inferInstance, h₂⟩

/-- Effective descent along faithfully flat extensions of discrete valuation rings with
strictly Henselian top ring implies it along all faithfully flat DVR extensions. -/
theorem dvrSmoothGroupSchemeDescent_of_strictHenselian
    (h : ∀ (R R' : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [HenselianLocalRing R']
      [IsSepClosed (IsLocalRing.ResidueField R')] [Algebra R R']
      [Module.FaithfullyFlat R R'] (G : GroupScheme (Spec (CommRingCat.of R'))),
      Smooth G.X.hom → IsSeparated G.X.hom → LocallyOfFiniteType G.X.hom →
        QuasiCompact G.X.hom →
        ∀ D : Datum (Spec.map (CommRingCat.ofHom (algebraMap R R'))) G,
          ∃ s : Solution D, Smooth s.obj.X.hom ∧ IsSeparated s.obj.X.hom ∧
            LocallyOfFiniteType s.obj.X.hom ∧ QuasiCompact s.obj.X.hom) :
    DvrSmoothGroupSchemeDescentStatement.{u} := by
  intro R R' _ _ _ _ _ _ _ _ G hsm hsep hlft hqc D
  obtain ⟨R'', _, _, _, _, _, _, _, -⟩ :=
    Langlands.CommutativeAlgebra.separableStrictHenselianDvrExtension R'
  let : Algebra R R'' := ((algebraMap R' R'').comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' R'' := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Module.FaithfullyFlat R R'' := Module.FaithfullyFlat.trans R R' R''
  let p := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  let q := Spec.map (CommRingCat.ofHom (algebraMap R' R''))
  obtain ⟨_, _, _⟩ := flat_quasiCompact_surjective_specMap_algebraMap R R'
  obtain ⟨_, _, _⟩ := flat_quasiCompact_surjective_specMap_algebraMap R' R''
  have hqp : q ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R R'')) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq R R' R'']
  let G'' := (GroupScheme.baseChange q).obj G
  have hsm'' : Smooth G''.X.hom := by
    change Smooth (pullback.snd G.X.hom q)
    infer_instance
  have hsep'' : IsSeparated G''.X.hom := by
    change IsSeparated (pullback.snd G.X.hom q)
    infer_instance
  have hlft'' : LocallyOfFiniteType G''.X.hom := by
    change LocallyOfFiniteType (pullback.snd G.X.hom q)
    infer_instance
  have hqc'' : QuasiCompact G''.X.hom := by
    change QuasiCompact (pullback.snd G.X.hom q)
    infer_instance
  have key : ∀ (P : Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of R))
      (_ : P = Spec.map (CommRingCat.ofHom (algebraMap R R''))) (E : Datum P G''),
      ∃ s : Solution E, Smooth s.obj.X.hom ∧ IsSeparated s.obj.X.hom ∧
        LocallyOfFiniteType s.obj.X.hom ∧ QuasiCompact s.obj.X.hom := by
    intro P hP E
    subst hP
    exact h R R'' G'' hsm'' hsep'' hlft'' hqc'' E
  obtain ⟨s, hs⟩ := key (q ≫ p) hqp (D.refine q)
  exact ⟨D.fpqcSolutionOfRefinement q s, hs⟩

end Langlands.GroupScheme.Descent
