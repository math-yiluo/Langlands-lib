import Langlands.GroupScheme.Descent.DvrStrictHenselianReduction
import Langlands.GroupScheme.Descent.DvrGenericAffineInvariantOpen
import Langlands.GroupScheme.Descent.DvrGenericCartierComplement
import Langlands.GroupScheme.Descent.DvrInvariantAffineOpen
import Langlands.GroupScheme.Descent.DvrCartierComplementAmpleProof
import Langlands.GroupScheme.Descent.InvariantCartierLineBundle
import Langlands.GroupScheme.Descent.FpqcPolarizedGroupSchemeEffectivity

/-! # Effective descent of smooth groups along DVR extensions from the field case -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.GroupScheme.Descent

/-- Effective descent of smooth groups along field extensions implies effective descent along
faithfully flat extensions of discrete valuation rings. -/
theorem dvrSmoothGroupSchemeDescent_of_fieldDescent
    (hF : FieldSmoothGroupSchemeDescentStatement.{u}) :
    DvrSmoothGroupSchemeDescentStatement.{u} := by
  apply dvrSmoothGroupSchemeDescent_of_strictHenselian
  intro R R' _ _ _ _ _ _ _ _ _ _ G hsm hsep hlft hqc D
  have : Smooth G.X.hom := hsm
  have : IsSeparated G.X.hom := hsep
  have : LocallyOfFiniteType G.X.hom := hlft
  have : QuasiCompact G.X.hom := hqc
  let p := Spec.algebraMap R R'
  obtain ⟨_, _, _⟩ := flat_quasiCompact_surjective_specMap_algebraMap R R'
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsNoetherian G.X.left := {}
  obtain ⟨QU, _, _, _, _⟩ := D.exists_genericOpenQuotient hF
  obtain ⟨X₁, hX₁, haff, hgen⟩ := QU.exists_genericAffine_invariantOpen
  obtain ⟨W, hWd, ⟨QW⟩⟩ := D.exists_fibreDense_invariantOpenQuotient X₁ hX₁ haff hgen
  obtain ⟨V, -, hVa, hV, ⟨QV⟩⟩ := QW.exists_fibreDense_affineOpen (injective_of_surjective_dvrSpec p)
  have hVd : FibreGenerizationDense G.X.hom (V : Set G.X.left) := by
    intro x
    obtain ⟨y, hy, hbase, hyx⟩ := hWd x
    obtain ⟨z, hz, hzbase, hzy⟩ := hV (⟨y, hy⟩ : W.toScheme)
    exact ⟨W.ι z, hz, hzbase.trans hbase, (hzy.map W.ι.continuous).trans hyx⟩
  obtain ⟨Z, hZv, hZi⟩ := QU.exists_invariantCartierComplement QV hVa hVd
  let L := D.equivariantCartierLineBundle Z hZi
  have hL : L.bundle.IsAmple := dvrCartierComplementAmple R' G hsm hsep hqc V Z hVa hVd hZv
  exact D.exists_fpqcSolution_of_equivariant_ample L hL hsm hsep hlft hqc

end Langlands.GroupScheme.Descent
