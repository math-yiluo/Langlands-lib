import Langlands.Representation.CuspidalInduction.ZeroSeparation

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.Covering.KaplanSzpruch Cover
attribute [local instance] RootMotion.affineSource RootMotion.pointTopology
universe k u v t w z
variable {κ : Type k} [Field κ] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type v} [Group E] [TopologicalSpace E] {q : E →* rationalPoints G}

open RootMotion RootMotion.Actual
variable {D : ParahoricBuildingData G} (h : ChartData D)
variable [IsTopologicalGroup E] [T2Space E] [TotallyDisconnectedSpace E] (ext : Extension q)
    {χ : q.ker →* κˣ} {A : SmoothRep.{k,v,w} κ E} {B : SmoothRep.{k,v,z} κ E}
    {O : Set (D.ReducedBuilding × Submodule κ A)}
    {R : Set (D.ReducedBuilding × Submodule κ B)}

variable {h ext}

theorem Constructed.zero_disjoint (a : Constructed h ext A O)
    (gen : Genuine χ A.representation) {j : At (strict h) q 0}
    (occ : Present (K := strict h) j A.representation)
    {x y : D.ReducedBuilding} (ne : x ≠ y) {v : A}
    (hx : v ∈ fixedVectors A.representation (j.restrict.lift x).range)
    (hy : v ∈ fixedVectors A.representation (j.restrict.lift y).range) : v = 0 := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  obtain ⟨law,_,i,hi,H,_⟩ := a
  let l : Splittings h.level q := ⟨0,j.restrict⟩
  have hl : Occurring h.level A.representation l := ⟨⟨⟨l.2,occ⟩,fun _ _ => bot_le⟩,occ⟩
  have he := (DepthLaw.start h.level law).unique hi hl
  subst i
  have hz := depth_level h.level ext gen hl.2 (fun _ _ _ => bot_le)
  apply H.history.zero_disjoint hz ne (v := v)
  · change v ∈ fixedVectors A.representation (level h.level l.2 x 0)
    rw [show level h.level l.2 x 0 = _ from level_eq h.level l.2 x]
    exact hx
  change v ∈ fixedVectors A.representation (level h.level l.2 y 0)
  rw [show level h.level l.2 y 0 = _ from level_eq h.level l.2 y]
  exact hy

end CuspidalInduction
