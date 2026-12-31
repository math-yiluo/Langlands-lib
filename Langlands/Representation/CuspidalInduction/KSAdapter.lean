import Langlands.Representation.CuspidalInduction.PointTopology
import Langlands.Representation.CuspidalInduction.RadicalAgreement
import Langlands.Representation.CuspidalInduction.LeastSection

/-! The Kaplan–Szpruch local splitting theorem. Use only the
equivariant uniqueness, and first shrink the section on H to B. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace CuspidalInduction.Cover
open Langlands Langlands.GroupScheme Langlands.Covering.KaplanSzpruch
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] RootMotion.affineSource RootMotion.pointTopology
universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {q : E →* rationalPoints G} (ks : LocalSplittingsStatement.{u,v})
    (hG : IsConnectedReductive G) (ext : Extension q)

include ks hG ext

theorem cover_properties : LocalCoverProperties q :=
  (ks F G hG E q ext.onto ext.cont ext.opened ext.finite ext.central).1

theorem uniform_section :
    ∃ B : Subgroup (rationalPoints G), IsOpen (B : Set (rationalPoints G)) ∧
      IsCompact (B : Set (rationalPoints G)) ∧ Nonempty (SectionAt q (conjugates B)) := by
  let _ : Smooth G.X.hom := hG.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  obtain ⟨hp,_,small⟩ := ks F G hG E q ext.onto ext.cont ext.opened ext.finite ext.central
  obtain ⟨H,ho,_,_,s,hs⟩ := hp.2.2.2.2.2 Set.univ Filter.univ_mem
  obtain ⟨B,le,op,cp,hb,_⟩ := small H s ho hs
  exact ⟨B,op,cp,local_section ext.onto hs le (fun a => (hb B le_rfl a).1)⟩

theorem ks_lifts (P U : Subgroup (rationalPoints G))
    (h : IsParabolicPair (G := G) P U) : HasCanonicalLift q P U :=
  ((ks F G hG E q ext.onto ext.cont ext.opened ext.finite ext.central).2.1 _ _ h).1

theorem ks_tests {κ V : Type*} [Field κ] [AddCommGroup V] [Module κ V]
    (π : Representation κ E V) :
    Vanishes π (canonicalRadicals (ProperPair G) q) ↔ LiftedTests q π :=
  upstairs_tests (fun P U h => (ks_lifts ks hG ext P U h.ks).1) π

theorem least_level {κ T V : Type*} [TopologicalSpace T] [MulAction (rationalPoints G) T]
    [Nonempty T] [Field κ] [AddCommGroup V] [Module κ V] [Nontrivial V]
    (D : DepthGeometry (rationalPoints G) T) {π : Representation κ E V} (sm : IsSmooth π) :
    IsLeast (splittingLevels D q π) (sInf (splittingLevels D q π)) := by
  obtain ⟨_,ho,_,⟨j⟩⟩ := uniform_section ks hG ext
  have e : splittingLevels D q π = levels D q π := by
    ext s
    exact ⟨fun ⟨j,x,hx⟩ => ⟨x,j,hx⟩,fun ⟨x,j,hx⟩ => ⟨j,x,hx⟩⟩
  rw [e]
  exact least_of_local D sm ext.onto ho j

end CuspidalInduction.Cover
