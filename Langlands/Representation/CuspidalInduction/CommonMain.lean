import Langlands.Representation.CuspidalInduction.CommonRealization

/-! Both theorem statements use the same commonOrbit at every carrier
universe. The choice is compatible with changes of carrier. -/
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

variable (hp : ((ringChar 𝓀[F] : ℕ) : κ) ≠ 0)
    (pro : ∀ y s, IsProPSubgroup (ringChar 𝓀[F]) (strict h y s))
    (contracts : ∀ P U, IsParabolicPair (G := G) P U → Contracts P U)
include hp pro contracts

theorem common_ordinary
    (esc : Escape (MonoidHom.id (rationalPoints G)) (radicals (ProperPair G)))
    (ks : LocalSplittingsStatement.{u,u}) (iw : IwasawaDecompositionStatement.{u})
    (generic : GenericMinimalParabolicStatement.{u}) (conj : MinimalParabolicConjugacyStatement.{u}) :
    letI : Smooth G.X.hom := D.isConnectedReductive.smooth
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    Theorem11.{k,u,u,w,z} κ (weak h) (strict h) := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : TotallyDisconnectedSpace (rationalPoints G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  let _ : Nonempty D.ReducedBuilding := ⟨D.apartmentMap (Classical.arbitrary D.Apartment)⟩
  have made (A : SmoothRep.{k,u,w} κ (rationalPoints G)) (a : Cuspidal G A) :=
    common_constructed h identity_extension hp pro contracts esc ks ((cuspidal_iff A).mp a).identity
  exact ⟨fun A _ => h.level.depth_min A.isSmooth,fun A _ => commonOrbit h identity_extension A,
    fun A a => (made A a).ordinary_spec a.1 iw generic conj,
    fun A B a b => (made A a).natural (made B b)⟩

variable [IsTopologicalGroup E] [T2Space E]
    (ext : Extension q) (esc : Escape q (radicals (ProperPair G)))
    (ks : LocalSplittingsStatement.{u,v}) {Cyc : Subgroup κˣ} (e : q.ker ≃* Cyc)

include ext esc ks
theorem common_assignment (C : Canonical q) :
    GenuineAssignment.{k,u,v,u,w,z} C e (strict h) := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : TotallyDisconnectedSpace E :=
    (cover_properties ks D.isConnectedReductive ext).2.2.2.1.totallyDisconnectedSpace
  let _ := MulAction.compHom D.ReducedBuilding q
  have input (A : SmoothRep.{k,v,w} κ E) (a : C.GenuineInput e A) :=
    (C.genuine_input_iff e A).mp a
  have made (A : SmoothRep.{k,v,w} κ E) (a : C.GenuineInput e A) :=
    common_constructed h ext hp pro contracts esc ks (input A a)
  exact ⟨fun A _ => commonOrbit h ext A,
    fun A a => ⟨(made A a).2.1,(made A a).types a.1 (input A a).2.1,
      fun j => (made A a).genuine e a.1 (input A a).2.1 j rfl⟩,
    fun A B a b => (made A a).natural (made B b)⟩

theorem common_genuine : TheoremA4.{k,u,v,u,w,z} e (strict h) := by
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
    common_assignment h hp pro contracts ext esc ks e C⟩
  intro A irr gen
  have law := chart_depth h hp pro ext ks A irr ((genuine_iff e A.representation).mpr gen)
  exact ⟨law,levels_interval h.level law,law.unique⟩

end CuspidalInduction
