import Langlands.Representation.RealReductive.CayleySeriesRestriction
import Langlands.Representation.RealReductive.OrthogonalSumRestriction
import Langlands.Representation.RealReductive.HarishChandraHilbertEmbedding

/-! # Retaining a connected discrete series in a summand -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup Topology
open scoped InnerProductSpace Classical Langlands.RealReductive
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2200000
open private exists_isometry_of_bounded_intertwiner from
  Langlands.Representation.RealReductive.HarishChandraHilbertEmbedding

/-- At least one summand contains a copy of the given connected discrete series. -/
theorem RealReductiveGroup.HasSeriesVector.exists_summand {σ : HilbertRepresentation.{v,w} G}
    {x : A} (hv : R.HasSeriesVector σ x) (hu : σ.IsUnitary)
    {ι : Type i} [Fintype ι] {τ : ι → HilbertRepresentation.{v,w} G}
    (hs : σ.IsOrthogonalSumOf τ) : ∃ a, R.HasSeriesVector (τ a) x := by
  obtain ⟨t,p,μ,π,hπ,hx,j,hj⟩ := hv
  obtain ⟨b,hb,_,hsum⟩ := hs
  let H := Subgroup.connectedComponentOfOne G
  have hi : π.IsIrreducible := hπ.2.2.2.2.1
  have hunit : π.IsUnitary := by
    intro g y z
    rw [← j.inner_map_map,hj,hj,hu,j.inner_map_map]
  let T (a : ι) := (b a).toContinuousLinearMap.adjoint.comp j.toContinuousLinearMap
  obtain ⟨a,ha⟩ : ∃ a, T a ≠ 0 := by
    by_contra! hz
    let : Nontrivial π.Space := hi.1
    obtain ⟨y,hy⟩ := exists_ne (0 : π.Space)
    obtain ⟨z,hz'⟩ := hsum (j y)
    change ∑ a, b a (z a) = j y at hz'
    apply hy
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← j.inner_map_map]
    nth_rw 2 [← hz']
    rw [inner_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have he : (b a).toContinuousLinearMap.adjoint (j y) = 0 := DFunLike.congr_fun (hz a) y
    change ⟪j y, (b a).toContinuousLinearMap (z a)⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, he, inner_zero_left]
  have hu' : (τ a).IsUnitary := HilbertRepresentation.isUnitary_of_isometricEmbedding (b a) (hb a).2 hu
  have hp : ∀ g z, (b a).toContinuousLinearMap.adjoint (σ.action g z) =
      (τ a).action g ((b a).toContinuousLinearMap.adjoint z) :=
    adjoint_mem_boundedIntertwiners (τ a).action σ.action hu' hu ⟨(b a).toContinuousLinearMap,(hb a).2⟩
  refine ⟨a,t,p,μ,π,hπ,hx,?_⟩
  apply exists_isometry_of_bounded_intertwiner π ((τ a).pullbackAlong H.subtype continuous_subtype_val)
    hunit (fun g => hu' g) hi (T a) ha
  intro g y
  change (b a).toContinuousLinearMap.adjoint (j (π.action g y)) = _
  rw [hj,hp]
  rfl

namespace ParabolicPair
variable (Q P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)

/-- Open inclusion of the inner component pair's zero Levi into the original one. -/
def innerComponentZeroLeviInclusion :
    (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup →* P.zeroLeviSubgroup :=
  (Q.zeroLeviParabolicCoefficientEquiv P hle).toMonoidHom.comp
    (Q.zeroLeviParabolic P hle).componentZeroLeviInclusion

theorem isOpenEmbedding_innerComponentZeroLeviInclusion :
    IsOpenEmbedding (Q.innerComponentZeroLeviInclusion P hle) :=
  (Q.zeroLeviParabolicCoefficientEquiv P hle).toHomeomorph.isOpenEmbedding.comp
    (Q.zeroLeviParabolic P hle).isOpenEmbedding_componentZeroLeviInclusion

/-- One may choose a unitary discrete-series constituent of the inner
component coefficient retaining the specified ambient parameter vector. -/
theorem exists_componentConstituent_hasSeriesVector (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hu : σ.IsUnitary) {x : A}
    (hv : P.zeroLevi.HasSeriesVector σ x) :
    ∃ τ : HilbertRepresentation.{v,w} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup,
      (Q.zeroLeviParabolic P hle).IsComponentConstituent (Q.zeroLeviParabolicCoefficient P hle σ) τ ∧
      (Q.zeroLeviParabolic P hle).componentPair.zeroLevi.IsIrreducibleDiscreteSeries τ ∧
      τ.IsUnitary ∧ (Q.zeroLeviParabolic P hle).componentPair.zeroLevi.HasSeriesVector τ x := by
  let B := Q.zeroLeviParabolic P hle
  let ρ := Q.zeroLeviParabolicCoefficient P hle σ
  have he : P.zeroLevi.dagger = B.componentPair.zeroLevi.dagger := by
    rw [P.zeroLevi_dagger,B.componentPair.zeroLevi_dagger]
    exact Q.zeroLevi_dagger.symm
  have hv' : B.componentPair.zeroLevi.HasSeriesVector (B.componentCoefficient ρ) x :=
    hv.pullbackAlong B.componentPair.zeroLevi (Q.innerComponentZeroLeviInclusion P hle)
      (Q.isOpenEmbedding_innerComponentZeroLeviInclusion P hle) (fun _ => rfl) he
  obtain ⟨n,τ,hs,hτ⟩ := B.exists_discreteSeries_componentCoefficient ρ
    (Q.zeroLeviParabolicCoefficient_discreteSeries P hle σ hd)
  obtain ⟨a,ha⟩ := hv'.exists_summand (fun g => hu (Q.innerComponentZeroLeviInclusion P hle g)) hs
  obtain ⟨b,hb,_,_⟩ := hs
  exact ⟨τ a,⟨(hb a).1,b a,(hb a).2⟩,(hτ a).1,(hτ a).2,ha⟩

end ParabolicPair
end Langlands.RealReductive
