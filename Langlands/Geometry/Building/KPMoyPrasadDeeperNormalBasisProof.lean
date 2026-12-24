import Langlands.Geometry.Building.KPMoyPrasadDeeperNormalBasis
import Langlands.BruhatTits.SpecialCompact.MoyPrasadNormalBasis
import Langlands.Geometry.Building.MoyPrasadTopology
import Langlands.Geometry.Building.MoyPrasadCommutatorGenerators
import Langlands.Geometry.Building.MoyPrasadProductCoordinates

/-! # Proof that deeper translated Moy–Prasad groups form a normal basis -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.BruhatTits.SpecialCompact
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

/-- The translated groups at depths strictly above `r` form a compact-open normal
basis relative to both the translated parahoric and the translated depth-`r` group. -/
theorem moyPrasadDeeperNormalBasis : MoyPrasadDeeperNormalBasisStatement.{u} := by
  intro F _ _ _ _ G _ P Zf hP hZ hZ2 hZo x g r
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let c := (MulAut.conj g).toMonoidHom
  let e := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
  let K (t : NNReal) := (Zf.moyPrasad x t).map c
  have himage (t : NNReal) : (K t : Set (rationalPoints G)) =
      e '' (Zf.moyPrasad x t : Set _) := rfl
  have hanti : Antitone K := fun _ _ h => Subgroup.map_mono (Zf.moyPrasad_antitone x h)
  have : Nonempty (Set.Ioi r) := (Set.nonempty_Ioi (a := r)).to_subtype
  -- The tail is cofinal in all depths, and conjugation preserves the intersection.
  have hsep : ⨅ s : Set.Ioi r, K s = ⊥ := by
    apply eq_bot_iff.mpr
    calc
      _ ≤ ⨅ t, K t := by
        refine le_iInf fun t => ?_
        let s : Set.Ioi r := ⟨max t (r + 1), lt_max_of_lt_right (lt_add_one r)⟩
        exact (iInf_le (fun s : Set.Ioi r => K s) s).trans (hanti (le_max_left _ _))
      _ = ⊥ := by
        unfold K
        rw [← Subgroup.map_iInf c (MulAut.conj g).injective,
          Zf.iInf_moyPrasad_eq_bot hP hZ.1 x, Subgroup.map_bot]
  -- The same family works inside every translated depth group up to depth r.
  have basis (t : NNReal) (ht : t ≤ r) :
      CompactOpenNormalBasis (K t) (Set.range fun s : Set.Ioi r => K s) := by
    refine compactOpenNormalBasis_of_antitone (K t) (fun s : Set.Ioi r => K s) ?_
      (fun s => hanti (ht.trans s.property.le)) (fun _ _ h => hanti h) ?_ ?_ hsep
    · rw [himage]
      exact (Zf.isCompact_moyPrasad hP hZo x t).image e.continuous
    · intro s
      rw [himage]
      exact e.isOpenMap _ (Zf.isOpen_moyPrasad hP.topologyCompatible hZo x s)
    · intro s
      have hn := (Zf.moyPrasad_le_parahoricAt x t).trans
        (Zf.parahoricAt_le_normalizer_moyPrasad hP hZ hZ2 x s)
      exact Subgroup.normal_subgroupOf_of_le_normalizer
        ((Subgroup.map_mono hn).trans (Subgroup.le_normalizer_map c))
  refine ⟨?_, basis r le_rfl⟩
  rw [← Zf.moyPrasad_zero x]
  exact basis 0 zero_le

end Langlands.Geometry.Building
