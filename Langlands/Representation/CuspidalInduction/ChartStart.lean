import Langlands.Representation.CuspidalInduction.RationalStatements
import Langlands.Representation.CuspidalInduction.ChartChoice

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

include hp pro ext ks
theorem chart_depth (A : SmoothRep κ E) (irr : A.IsIrreducible)
    {χ : q.ker →* κˣ} (gen : Genuine χ A.representation) :
    DepthLaw (strict h) q A.representation := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ : Nonempty D.ReducedBuilding := ⟨D.apartmentMap (Classical.arbitrary D.Apartment)⟩
  obtain ⟨B,op,_,⟨j⟩⟩ := uniform_section ks D.isConnectedReductive ext
  refine union_minimum h.level ext A.isSmooth irr gen hp pro op j D.apartmentMap ?_
    (chart_generation h.level h.Z (chart h))
  intro y z
  obtain ⟨e⟩ := pair h y z
  exact ⟨e.g,e.a,e.b,e.fst.symm,e.snd.symm⟩

include fg contracts esc
theorem chart_admissible (A : SmoothRep κ E) (irr : A.IsIrreducible)
    (van : Vanishes A.representation (canonicalRadicals (ProperPair G) q)) :
    IsAdmissible A.representation := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  obtain ⟨B,op,_,⟨j⟩⟩ := uniform_section ks D.isConnectedReductive ext
  let x := D.apartmentMap (Classical.arbitrary D.Apartment)
  exact (cuspidal_support (ProperPair G) h.level x
    (fun P U hu => contracts P U hu.ks) ext fg op j esc A.isSmooth irr van pro hp).1

end CuspidalInduction
