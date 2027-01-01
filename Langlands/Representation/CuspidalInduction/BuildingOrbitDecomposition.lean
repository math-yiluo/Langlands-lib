import Langlands.Representation.CuspidalInduction.OrbitDecompositionProof
import Langlands.Representation.CuspidalInduction.ActualArc
import Langlands.Representation.CuspidalInduction.Detection

/-! Evaluated point systems and strict-depth averages on the reduced building. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology
attribute [local instance] affineSource pointTopology
universe k u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
    {κ : Type k} [Field κ] {V : Type w} [AddCommGroup V] [Module κ V]
    {π : Representation κ (rationalPoints G) V}

/-- The point operators can come from any evaluated consistent system. -/
theorem evaluatedOrbitDecomposition (sm : IsSmooth π)
    {P : D.ReducedBuilding → Module.End κ V}
    {face : D.ReducedBuilding → D.ReducedBuilding → Prop}
    (c : Consistent face (seg D) P) (e : Equivariant π P) :
    letI := h.metric
    letI : Smooth G.X.hom := D.isConnectedReductive.smooth
    letI := rationalPoint_isTopologicalGroup F G
    IsDiscrete {x | P x ≠ 0} →
      ∃ s : SeparatedFamily π P, s.Decomposes h.level.openStab ∧
        s.OrbitConsequences h.level.openStab := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ := rationalPoint_isTopologicalGroup F G
  intro hd
  exact discreteOrbitDecomposition sm (arcs h) hd e c.idem c.convex h.level.openStab

/-- A concrete consumer at strict depth `b`. The support test uses the actual
fixed subspaces and no finite-dimensionality of these subspaces. -/
theorem strictAverageOrbitDecomposition (sm : IsSmooth π) (b : ℝ≥0)
    (units : ∀ x, Compact.InvertibleProOrder κ (strict h x b)) :
    letI := h.metric
    letI : Smooth G.X.hom := D.isConnectedReductive.smooth
    letI := rationalPoint_isTopologicalGroup F G
    let A : D.ReducedBuilding → CompactOpenData κ (rationalPoints G) :=
      fun x => ⟨strict h x b,h.level.isOpen x b,h.level.compact x b,units x⟩
    IsDiscrete {x | fixedVectors π (strict h x b) ≠ ⊥} →
      ∃ s : SeparatedFamily π (fun x => (A x).avg sm),
        s.Decomposes h.level.openStab ∧ s.OrbitConsequences h.level.openStab := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ := rationalPoint_isTopologicalGroup F G
  intro A hd
  have c : Consistent Eq (seg D) (fun x => (A x).avg sm) :=
    consistent_averages A sm (fun x y e => e ▸ le_rfl) (singleton h)
      (fun x z _ y hy => along_actual h b x z y hy)
  have e : Equivariant π (fun x => (A x).avg sm) :=
    equivariant_averages A sm (fun g x => h.level.conjugates g x b)
  apply evaluatedOrbitDecomposition h sm c e
  refine hd.mono fun x hx => ?_
  change fixedVectors π (A x).H ≠ ⊥
  rw [← (A x).image sm]
  exact mt LinearMap.range_eq_bot.mp hx

end CuspidalInduction.RootMotion.Actual
