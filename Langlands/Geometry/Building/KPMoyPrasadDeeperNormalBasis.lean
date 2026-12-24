import Langlands.Geometry.Building.KPMoyPrasadDoubleRootStatement
import Langlands.BruhatTits.SpecialCompact.SmallSubgroupPredicates

/-! # Deeper translated Moy–Prasad groups as small open normal subgroups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.BruhatTits.SpecialCompact
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

/-- Supplied open centralizer filtrations satisfying the filtration axioms and the
double-root commutator condition. At every apartment point `x`, rational element `g`
and depth `r`, the translated groups `g P_{x,s} g⁻¹` with `s > r` form a compact-open
basis of identity neighbourhoods of `G(F)`. Each member is normal both in the
translated parahoric `g P_x g⁻¹` and in the translated depth-`r` group
`g P_{x,r} g⁻¹`. -/
def MoyPrasadDeeperNormalBasisStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (Zf : P.CentralizerFiltration),
    P.SatisfiesApartmentAxioms → Zf.SatisfiesFiltrationAxioms →
    Zf.IsDoubleRootCommutatorFriendly → Zf.IsOpenFiltration →
    ∀ (x : P.Apartment) (g : rationalPoints G) (r : NNReal),
      letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
      letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
      let c := (MulAut.conj g).toMonoidHom
      let B := Set.range fun s : Set.Ioi r => (Zf.moyPrasad x s).map c
      CompactOpenNormalBasis ((P.parahoricAt x).map c) B ∧
        CompactOpenNormalBasis ((Zf.moyPrasad x r).map c) B

end Langlands.Geometry.Building
