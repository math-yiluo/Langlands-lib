import Langlands.Representation.CuspidalInduction.ChartHistory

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
    (hp : ((ringChar 𝓀[F] : ℕ) : κ) ≠ 0)
    (pro : ∀ y s, IsProPSubgroup (ringChar 𝓀[F]) (strict h y s))
    (fg : ZCompact.AlmostFG (Subgroup.center (rationalPoints G)))
    (contracts : ∀ P U, IsParabolicPair (G := G) P U → Contracts P U)
variable [IsTopologicalGroup E] [T2Space E]
    (ext : Extension q) (esc : Escape q (radicals (ProperPair G)))
    (ks : LocalSplittingsStatement.{u,v})

include hp pro fg contracts ext esc ks
theorem select_history [TotallyDisconnectedSpace E] {χ : q.ker →* κˣ}
    (A : SmoothRep.{k,v,w} κ E) (a : GenuineCuspidal (ProperPair G) χ A) :
    ∃ O, Constructed h ext A O := by
  let _ := h.metric
  let _ := iso_smul h
  let _ : Nonempty D.ReducedBuilding := ⟨D.apartmentMap (Classical.arbitrary D.Apartment)⟩
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ := MulAction.compHom D.ReducedBuilding q
  let _ : ContinuousConstSMul E D.ReducedBuilding := ⟨fun e => continuous_const_smul (q e)⟩
  have law := chart_depth h hp pro ext ks A a.1 a.2.1
  have adm := chart_admissible h hp pro fg contracts ext esc ks A a.1 a.2.2
  obtain ⟨i,hi,_⟩ := DepthLaw.start h.level law
  have units : (upstairs h ext i.2).InvertibleLevels κ :=
    fun x s => level_units h.level i.2 ext hp a.2.1.1 x s (pro x s)
  obtain ⟨H⟩ := FinalHistory.exists_of_laws (A := A) (retains_upstairs h ext i.2) units
    (lifted_laws h ext i.2 (fun P U hu => contracts P U hu.ks) κ) a.1 a.2.2 adm
  exact ⟨_,law,adm,i,hi,H,rfl⟩

end CuspidalInduction
