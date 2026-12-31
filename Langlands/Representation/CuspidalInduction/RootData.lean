import Langlands.Representation.CuspidalInduction.RealSeparation
import Langlands.Representation.CuspidalInduction.RootProducts
import Langlands.Representation.CuspidalInduction.PointTopology
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen

/-! The apartment inputs, keeping the depth-zero radical bound separate
from the positive-depth exchange identity. No decomposition of the
whole depth-zero parahoric into three factors is postulated. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.BruhatTits.SpecialCompact
open Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}

structure RootData (Z : P.CentralizerFiltration) : Prop where
  apartment : P.SatisfiesApartmentAxioms
  filtration : Z.SatisfiesFiltrationAxioms
  double : Z.IsDoubleRootCommutatorFriendly
  opens : Z.IsOpenFiltration
  basis : MoyPrasadDeeperNormalBasisStatement.{u}
  ex : Exchange Z
  radical : ∀ {v : TranslationSpace P.i} {m : cocharacterLattice P.S}, Signs (P := P) v m →
    positive P.i v = (Dynamic.unipotent (CommGroupScheme.groupHom m ≫ P.i)).carrier (Over.mk (𝟙 _))
  chamber : ∀ (x : P.Apartment) (m : cocharacterLattice P.S), IsGenericCocharacter P.i m →
    (Dynamic.unipotent (CommGroupScheme.groupHom m ≫ P.i)).carrier (Over.mk (𝟙 _)) ⊓
      P.parahoricAt x ≤ part P x 0 m

namespace RootData
variable {Z : P.CentralizerFiltration} (A : RootData Z)

theorem strict_mem (Z : P.CentralizerFiltration) (x : P.Apartment)
    (r : ℝ≥0) (g : rationalPoints G) :
    g ∈ Z.moyPrasadPlus x r ↔ ∃ t > r, g ∈ Z.moyPrasad x t :=
  Levels.mem _ (Z.moyPrasad_antitone x) r g

theorem strict_sub (Z : P.CentralizerFiltration) (x : P.Apartment)
    (r : ℝ≥0) : Z.moyPrasadPlus x r ≤ P.parahoricAt x :=
  (Z.moyPrasadPlus_le x r).trans (Z.moyPrasad_le_parahoricAt x r)

include A

theorem at_one (x : P.Apartment) (r : ℝ≥0) :
    CompactOpenNormalBasis (P.parahoricAt x)
      (Set.range fun t : Set.Ioi r => Z.moyPrasad x t) := by
  have e : (MulAut.conj (1 : rationalPoints G)).toMonoidHom = MonoidHom.id _ := by
    ext g
    simp
  have B := (A.basis F G P Z A.apartment A.filtration A.double A.opens x 1 r).1
  simpa only [e,Subgroup.map_id] using B

theorem stable {x : P.Apartment} {g : rationalPoints G} (hg : g ∈ P.parahoricAt x)
    (r : ℝ≥0) : MovesGroup g (Z.moyPrasadPlus x r) (Z.moyPrasadPlus x r) :=
  Levels.moves _ (Z.moyPrasad_antitone x) (A.at_one x) r hg

theorem neighbourhoods (x : P.Apartment) :
    (𝓝 (1 : rationalPoints G)).HasBasis (fun _ : ℝ≥0 => True)
      (fun r => (Z.moyPrasadPlus x r : Set (rationalPoints G))) :=
  Levels.neighbourhoods _ (Z.moyPrasad_antitone x) (A.at_one x)

theorem normalizes (v : TranslationSpace P.i) (l : rationalPoints G)
    (hl : l ∈ middle P.i v) : MovesGroup l (positive P.i v) (positive P.i v) := by
  obtain ⟨m,s⟩ := integral (P := P) v
  rw [A.radical s]
  exact Subgroup.mem_normalizer_iff.mp (Dynamic.centralizer_le_normalizer_unipotent _ _ (s.levi hl))

theorem normalizes_opposite (v : TranslationSpace P.i) (l : rationalPoints G)
    (hl : l ∈ middle P.i v) : MovesGroup l (positive P.i (-v)) (positive P.i (-v)) := by
  apply A.normalizes
  simpa only [middle,zero_neg] using hl

theorem in_chamber (x : P.Apartment) (v : TranslationSpace P.i) :
    ∃ n : cocharacterLattice P.S, IsGenericCocharacter P.i n ∧
      (∀ a : relativeRoots P.i, 0 < latticePairing P.S a.val n → 0 ≤ rootForm P.i a v) ∧
      positive P.i v ⊓ P.parahoricAt x ≤ part P x 0 n := by
  obtain ⟨m,s⟩ := integral (P := P) v
  obtain ⟨n,gen,hp,hn⟩ := s.generic
  exact ⟨n,gen,hn,fun _ hg => A.chamber x n gen ⟨radical_le (P := P) hp hg.1,hg.2⟩⟩

theorem radical_closed (v : TranslationSpace P.i) :
    IsClosed (positive P.i v : Set (rationalPoints G)) := by
  let _ : T2Space F := BruhatTits.localField_t2Space F
  obtain ⟨m,s⟩ := integral (P := P) v
  rw [A.radical s]
  let χ := CommGroupScheme.groupHom m ≫ P.i
  exact isClosed_rationalPoint_subgroup F (Dynamic.unipotent χ) (Dynamic.Affine.unipotentHom χ)
    (Dynamic.Affine.isRepresentedBy_unipotentHom χ) (Dynamic.Affine.isClosedSubgroup_unipotentHom χ)

end RootData
end CuspidalInduction.RootMotion
