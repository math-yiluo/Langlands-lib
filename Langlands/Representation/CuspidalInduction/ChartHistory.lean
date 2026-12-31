import Langlands.Representation.CuspidalInduction.ChartStart
import Langlands.Representation.CuspidalInduction.CompactOccurrence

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

/-- Evidence of how the orbit was produced. The filtration for a history
is determined by the least occurring splitting. -/
def Constructed (A : SmoothRep κ E) (O : Set (D.ReducedBuilding × Submodule κ A)) : Prop :=
  letI := h.metric
  letI := MulAction.compHom D.ReducedBuilding q
  DepthLaw (strict h) q A.representation ∧ IsAdmissible A.representation ∧
  ∃ i : Splittings h.level q, Occurring h.level A.representation i ∧
    ∃ H : FinalHistory (upstairs h ext i.2) A, O = locus H.refinement.last

variable {h ext}

theorem Constructed.compact (a : Constructed h ext A O) (b : Constructed h ext B R)
    (e : CompactEquiv A.representation B.representation) :
    (fun p : D.ReducedBuilding × Submodule κ A => (p.1,p.2.map e.lin.toLinearMap)) '' O = R := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  obtain ⟨law,_,i,hi,H,rfl⟩ := a
  obtain ⟨_,_,j,hj,L,rfl⟩ := b
  have same := (DepthLaw.start h.level law).unique (compact_occurring h.level e.symm hj) hi
  subst j
  exact H.compact_locus L (retains_upstairs h ext i.2) e

theorem Constructed.natural (a : Constructed h ext A O) (b : Constructed h ext B R)
    (e : A.representation.Equiv B.representation) : transport e O = R :=
  a.compact b (CompactEquiv.ofEquiv e)

theorem Constructed.real (a : Constructed h ext A O) (irr : A.IsIrreducible)
    (gen : Genuine χ A.representation) :
    letI := h.metric
    ∀ i : Splittings h.level q, Occurring h.level A.representation i →
      RealizesAt h.level χ A.representation i O := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  obtain ⟨law,adm,j,hj,L,rfl⟩ := a
  intro i hi
  have same := (DepthLaw.start h.level law).unique hi hj
  subst i
  refine realizes_at h.level ext gen irr adm j
    (L.refinement.separated (arcs h)) (L.refinement.nonzero _) ?_
  intro x
  have fx := L.refinement.fixed x
  have eq := depth_level h.level ext gen hj.2 (fun s l hl => hj.1.2 ⟨l,hl⟩)
  change LinearMap.range _ ≤ fixedVectors A.representation
    (level h.level j.2 x (depth A.representation (level h.level j.2))) at fx
  rwa [eq,level_eq] at fx

theorem Constructed.types (a : Constructed h ext A O) (irr : A.IsIrreducible)
    (gen : Genuine χ A.representation) :
    letI := MulAction.compHom D.ReducedBuilding q
    OrbitTypes.{k,v,u,w,z} A.representation O := by
  let _ := h.metric
  let _ := MulAction.compHom D.ReducedBuilding q
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  obtain ⟨i,hi,_⟩ := DepthLaw.start h.level a.1
  exact (a.real irr gen i hi).types h.level ext A.isSmooth irr (a.natural a)

end CuspidalInduction
