import Langlands.Representation.CuspidalInduction.ChartStart
import Langlands.Representation.CuspidalInduction.AllParabolics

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

variable (esc : Escape (MonoidHom.id (rationalPoints G)) (radicals (ProperPair G)))
    (ks : LocalSplittingsStatement.{u,u})
    (iw : IwasawaDecompositionStatement.{u})
    (generic : GenericMinimalParabolicStatement.{u})
    (conj : MinimalParabolicConjugacyStatement.{u})
    (contains : ParabolicContainsMinimalStatement.{u})

include hp pro fg contracts esc ks iw generic conj contains
theorem ordinary_main :
    letI : Smooth G.X.hom := D.isConnectedReductive.smooth
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    Theorem11.{k,u,u,w,z} κ (weak h) (strict h) := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : Nonempty D.ReducedBuilding := ⟨D.apartmentMap (Classical.arbitrary D.Apartment)⟩
  have ext : Extension (MonoidHom.id (rationalPoints G)) := identity_extension
  let s := chart_choice h hp pro fg (fun P U hu => contracts P U hu.ks)
    ext (1 : (MonoidHom.id (rationalPoints G)).ker →* κˣ) esc ks
  let l (A : SmoothRep.{k,u,w} κ (rationalPoints G)) (a : Cuspidal G A) :=
    (cuspidal_iff A).mp a
  refine ⟨fun A _ => h.level.depth_min A.isSmooth,
    fun A a => ordinarySelected s A (l A a),fun A a => ?_,?_⟩
  · have real := ordinarySelected_spec s A (l A a)
    refine ⟨chart_admissible h hp pro fg contracts ext esc ks A a.1 (l A a).identity.2.2,
      real,ordinarySelected_types s A (l A a),?_⟩
    intro hr x W hit P i hi
    exact equation_12_1 h iw generic conj contains i hi real hit hr
  exact fun A B a b f => ordinarySelected_natural s A (l A a) B (l B b) f

end CuspidalInduction
