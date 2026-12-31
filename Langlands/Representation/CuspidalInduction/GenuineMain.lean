import Langlands.Representation.CuspidalInduction.ChartStart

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

variable {Cyc : Subgroup κˣ} (e : q.ker ≃* Cyc)
include hp pro fg contracts ext esc ks

theorem genuine_assignment (C : Canonical q) :
    GenuineAssignment.{k,u,v,u,w,z} C e (strict h) := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let s := chart_choice h hp pro fg (fun P U hu => contracts P U hu.ks) ext (character e) esc ks
  let l (A : SmoothRep.{k,v,w} κ E) (a : C.GenuineInput e A) :=
    (C.genuine_input_iff e A).mp a
  let _ := MulAction.compHom D.ReducedBuilding q
  refine ⟨fun A a => selected s A (l A a),fun A a => ?_,?_⟩
  · have law := chart_depth h hp pro ext ks A a.1 (l A a).2.1
    exact ⟨chart_admissible h hp pro fg contracts ext esc ks A a.1 (l A a).2.2,
      selected_types s A (l A a) ext,selected_at_depth e s A (l A a) law⟩
  exact fun A B a b f => selected_natural s A (l A a) B (l B b) f

theorem genuine_main : TheoremA4.{k,u,v,u,w,z} e (strict h) := by
  let _ := h.metric
  let _ : Finite q.ker := ext.finite
  let _ : Finite Cyc := Finite.of_equiv q.ker e.toEquiv
  have cyc : IsCyclic Cyc :=
    isCyclic_of_injective_ringHom ((Units.coeHom κ).comp Cyc.subtype)
      (Units.val_injective.comp Subtype.val_injective)
  have C := canonical ext D.isConnectedReductive ks
  let x := D.apartmentMap (Classical.arbitrary D.Apartment)
  refine ⟨cover_properties ks D.isConnectedReductive ext,inferInstance,cyc,
    kernel_units (character_injective e),?_,C,
    coherent ext D.isConnectedReductive ks contracts h.level x C,
    genuine_assignment h hp pro fg contracts ext esc ks e C⟩
  intro A irr gen
  have law := chart_depth h hp pro ext ks A irr ((genuine_iff e A.representation).mpr gen)
  exact ⟨law,levels_interval h.level law,law.unique⟩

end CuspidalInduction
