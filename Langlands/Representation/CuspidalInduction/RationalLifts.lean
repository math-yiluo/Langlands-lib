import Langlands.Representation.CuspidalInduction.RationalInput
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen
import Langlands.Covering.KaplanSzpruch.ParabolicPoints
import Langlands.Covering.KaplanSzpruch.ContractedLifts
import Langlands.Covering.KaplanSzpruch.CoverTopology

/-! Construct all canonical radical lifts on the given extension before
choosing a building, depth, local splitting, or coefficients. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace CuspidalInduction.Cover
open Langlands Langlands.GroupScheme Langlands.Covering.KaplanSzpruch
open Langlands.AlgebraicGeometry.PointTopology
attribute [local instance] RootMotion.affineSource RootMotion.pointTopology
universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G)
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {q : E →* rationalPoints G} (ext : Extension q)

include hG
theorem rational_contracts (P U : Subgroup (rationalPoints G))
    (h : IsParabolicPair (G := G) P U) : Contracts P U := by
  obtain ⟨_,n,g,hg,lim,_⟩ := h.contraction hG
  exact contracts_of_joint n hg lim

include ext
theorem rational_cover : LocalCoverProperties q := by
  let _ : Smooth G.X.hom := hG.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  exact localCoverProperties (BruhatTits.rationalPoint_isLocallyProfinite F G)
    ext.onto ext.cont ext.opened ext.finite ext.central

theorem rational_canonical : Canonical q := by
  let _ : Smooth G.X.hom := hG.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  intro P U h
  obtain ⟨_,n,g,hg,lim,fac⟩ := h.contraction hG
  apply hasCanonicalLift_of_contracting (rational_cover hG ext) _ hg lim
  · intro p hp
    obtain ⟨u,hu,m,_,comm,eq⟩ := fac p hp
    exact ⟨u,hu,m,comm,eq⟩
  intro p hp
  refine Subgroup.mem_normalizer_iff.mpr fun a => ⟨n p hp a,fun ha => ?_⟩
  simpa [mul_assoc] using n _ (P.inv_mem hp) _ ha

end CuspidalInduction.Cover
