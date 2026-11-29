import Langlands.GroupScheme.Descent.FpqcInvariantOpenGluing
import Langlands.GroupScheme.Descent.FpqcSchemeSolutionGeometry
import Langlands.AlgebraicGeometry.Picard.EquivariantSectionDescent
import Langlands.AlgebraicGeometry.Picard.AmpleFiniteAffineOpen
import Langlands.AlgebraicGeometry.Picard.AmpleSectionOpenBasisProof

/-! # Effective descent of group schemes with an equivariant ample line bundle -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard

namespace Langlands.GroupScheme.Descent.Datum

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} (D : Datum p G)

/-- The equivalence relation on scheme-valued points supplied by the Čech datum. -/
abbrev schemeEquivalenceRelation : SchemeEquivalenceRelation.{u} :=
  ⟨G.X.left, D.relationScheme, D.source, D.target, inferInstance,
    D.relation_refl, D.relation_symm, D.relation_trans⟩

variable [IsAffine B] [IsAffine S] [Flat p] [Surjective p] [QuasiCompact p]

/-- An equivariant ample line bundle supplies an invariant quasi-affine
open neighborhood of every point, so the underlying descent is effective. -/
theorem nonempty_schemeSolution_of_equivariant_ample (L : EquivariantLineBundle D.schemeEquivalenceRelation)
    (hL : L.bundle.IsAmple) : Nonempty (SchemeSolution D) := by
  let E := D.schemeEquivalenceRelation
  have hcart : IsPullback E.t (E.s ≫ G.X.hom) (G.X.hom ≫ p) p := by
    change IsPullback D.source (D.target ≫ G.X.hom) (G.X.hom ≫ p) p
    rw [D.target_base]
    exact D.source_pullback.paste_vert (IsPullback.of_hasPullback p p)
  have : CompactSpace G.X.left := hL.compactSpace
  have : QuasiSeparatedSpace G.X.left := hL.quasiSeparatedSpace
  refine ⟨InvariantQuasiAffineOpens.schemeSolution D ?_⟩
  intro x
  obtain ⟨n, hn, σ, hxσ, _⟩ := hL.exists_section x
  obtain ⟨c, hxc, hinv⟩ := EquivariantModule.exists_invariant_section p G.X.hom hcart
    (Langlands.Scheme.Modules.tensorPow L.bundle.obj n)
    (tensorPow_isLocallyFreeRankOne E.U L.bundle n) (L.tensorPowModule n) σ x hxσ
  exact ⟨⟨L.bundle.sectionOpen c, hL.quasiAffine_sectionOpen hn c, hinv.symm⟩, hxc⟩

/-- Polarized effectivity, including the reflected geometric properties of
the descended group scheme. -/
theorem exists_fpqcSolution_of_equivariant_ample (L : EquivariantLineBundle D.schemeEquivalenceRelation)
    (hL : L.bundle.IsAmple) (hsm : Smooth G.X.hom) (hsep : IsSeparated G.X.hom)
    (hlft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom) :
    ∃ s : Solution D, Smooth s.obj.X.hom ∧ IsSeparated s.obj.X.hom ∧
      LocallyOfFiniteType s.obj.X.hom ∧ QuasiCompact s.obj.X.hom := by
  obtain ⟨s⟩ := D.nonempty_schemeSolution_of_equivariant_ample L hL
  exact s.exists_fpqcSolution hsm hsep hlft hqc

end Langlands.GroupScheme.Descent.Datum

namespace Langlands.GroupScheme.Descent

/-- A smooth separated group-scheme datum of finite type along an affine fpqc
cover is effective when it carries an equivariant ample line bundle. -/
def FpqcPolarizedGroupSchemeEffectivityStatement : Prop :=
  ∀ (B S : Scheme.{u}) [IsAffine B] [IsAffine S]
    (p : S ⟶ B) [Flat p] [Surjective p] [QuasiCompact p]
    (G : GroupScheme S) (D : Datum p G)
    (L : EquivariantLineBundle D.schemeEquivalenceRelation),
    L.bundle.IsAmple → Smooth G.X.hom → IsSeparated G.X.hom →
      LocallyOfFiniteType G.X.hom → QuasiCompact G.X.hom →
      ∃ s : Solution D, Smooth s.obj.X.hom ∧ IsSeparated s.obj.X.hom ∧
        LocallyOfFiniteType s.obj.X.hom ∧ QuasiCompact s.obj.X.hom

theorem fpqcPolarizedGroupSchemeEffectivity :
    FpqcPolarizedGroupSchemeEffectivityStatement.{u} := by
  intro B S _ _ p _ _ _ G D L hL hsm hsep hlft hqc
  exact D.exists_fpqcSolution_of_equivariant_ample L hL hsm hsep hlft hqc

end Langlands.GroupScheme.Descent
