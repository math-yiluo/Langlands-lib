import Langlands.Representation.CuspidalInduction.CommonOrbit
import Langlands.Representation.CuspidalInduction.OrdinaryMain
import Langlands.Representation.CuspidalInduction.GenuineMain
import Langlands.GroupScheme.Rational.ParabolicContainsMinimalProof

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

variable {h}

section Genuine
variable [IsTopologicalGroup E] [T2Space E] [TotallyDisconnectedSpace E]
    {ext : Extension q} {Cyc : Subgroup κˣ}
    {A : SmoothRep.{k,v,w} κ E} {O : Set (D.ReducedBuilding × Submodule κ A)}

theorem Constructed.genuine (a : Constructed h ext A O) (e : q.ker ≃* Cyc)
    (irr : A.IsIrreducible) (gen : Genuine (character e) A.representation)
    {r : ℝ≥0} (j : At (strict h) q r) (dr : r = coverDepth (strict h) q A.representation)
    (occ : Present (K := strict h) j A.representation) :
    GenuineOrbit e (strict h) A.representation j O := by
  let _ := h.metric
  subst r
  have least := a.1.1
  rw [levels_eq] at least
  exact RealizesAt.genuine h.level e (a.real irr gen ⟨_,j.restrict⟩ ⟨least,occ⟩)

end Genuine

section Ordinary
variable [IsTopologicalGroup (rationalPoints G)] [T2Space (rationalPoints G)]
    [TotallyDisconnectedSpace (rationalPoints G)]
    {A : SmoothRep.{k,u,w} κ (rationalPoints G)}
    {O : Set (D.ReducedBuilding × Submodule κ A)}

theorem Constructed.ordinary (a : Constructed h identity_extension A O)
    (irr : A.IsIrreducible) : Realizes A.representation (strict h) O := by
  let _ := h.metric
  obtain ⟨i,hi,_⟩ := DepthLaw.start h.level a.1
  exact ordinary_orbit h.level A.representation hi (a.real irr (identity_genuine _) i hi)

theorem Constructed.ordinary_spec (a : Constructed h identity_extension A O)
    (irr : A.IsIrreducible) (iw : IwasawaDecompositionStatement.{u})
    (generic : GenericMinimalParabolicStatement.{u}) (conj : MinimalParabolicConjugacyStatement.{u}) :
    IsAdmissible A.representation ∧ Realizes A.representation (strict h) O ∧
    OrbitTypes.{k,u,u,w,z} A.representation O ∧ PositiveType (weak h) (strict h) A O := by
  have real := a.ordinary irr
  refine ⟨a.2.1,real,a.types irr (identity_genuine _),?_⟩
  intro hr x W hit P i hi
  exact equation_12_1 h iw generic conj parabolicContainsMinimalStatement i hi real hit hr

end Ordinary
end CuspidalInduction
