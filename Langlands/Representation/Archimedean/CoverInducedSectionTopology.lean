import Langlands.Representation.Archimedean.CoverInductionInStagesSmoothness
import Langlands.Representation.Archimedean.CoverInductionParameter

/-!
# Compact derivative topology on normalized induced sections

The full right derivative words on the lifted maximal compact define the topology
at each parameter. Multiplication by the minimal parameter twist is continuous.
-/

namespace Langlands.Archimedean

open Langlands.RealReductive
open scoped _root_.Topology

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E]
  (p : E →* G) (P : ParabolicPair R)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : P.coverM p →* (W →L[ℂ] W))

/-- Uniform convergence of the full right derivative words on the lifted maximal compact. -/
noncomputable abbrev coverInducedSectionTopology (ν : P.ComplexDual) :
    TopologicalSpace ↥(P.inducedSmooth p τ ν) :=
  ⨅ w : List ↥R.lieAlgebra, TopologicalSpace.induced
    (fun F : P.inducedSmooth p τ ν => UniformFun.ofFun (fun k : R.coverMaximalCompact p =>
      iteratedRightDerivative (R.coverOneParameter p) w F.val k.val)) inferInstance

/-- The derivative topology is initial with respect to the compact supremum norm coordinates. -/
theorem continuous_coverInducedSectionTopology_iff [CompactSpace ↥(R.coverMaximalCompact p)]
    {ν : P.ComplexDual} {X : Type*} [TopologicalSpace X] {f : X → P.inducedSmooth p τ ν} :
    Continuous[inferInstance, coverInducedSectionTopology p P τ ν] f ↔
      ∀ w, Continuous (fun x => coverInducedSectionRightWord p P τ ν w (f x)) := by
  rw [coverInducedSectionTopology, continuous_iInf_rng]
  refine forall_congr' fun w => ?_
  rw [continuous_induced_rng]
  have he := BoundedContinuousFunction.isEmbedding_coeFn.comp
    (ContinuousMap.isometryEquivBoundedOfCompact
      (α := R.coverMaximalCompact p) (β := W)).isometry.isEmbedding
  let g (x : X) := coverInducedSectionRightWord p P τ ν w (f x)
  exact (he.continuous_iff (f := g)).symm

/-- A compact right derivative coordinate is continuous on the smooth section space. -/
theorem continuous_coverInducedSectionRightWord [CompactSpace ↥(R.coverMaximalCompact p)]
    (ν : P.ComplexDual) (w : List ↥R.lieAlgebra) :
    Continuous[coverInducedSectionTopology p P τ ν, inferInstance]
      (coverInducedSectionRightWord p P τ ν w) := by
  let : TopologicalSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionTopology p P τ ν
  exact (continuous_coverInducedSectionTopology_iff p P τ (f := id)).mp continuous_id w

/-- The minimal parameter twist is continuous in the compact derivative topologies. -/
theorem continuous_twistInducedSection [IsTopologicalGroup E] (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (ν ν' : P.ComplexDual) :
    Continuous[coverInducedSectionTopology p P τ ν, coverInducedSectionTopology p P τ ν']
      (twistInducedSection p P τ hp hP ν ν') := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : CompactSpace ↥(R.coverMaximalCompact p) :=
    isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let : TopologicalSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionTopology p P τ ν
  apply (continuous_coverInducedSectionTopology_iff p P τ).mpr
  intro w
  apply ContinuousMap.continuous_of_continuous_uncurry
  let c (g : E) := Complex.exp ((ν - ν') (P.coverSplitCoordinate p hp hP g))
  have hc : IsSmoothAlong (R.coverOneParameter p) c :=
    isSmoothAlong_coverSplitExp p P hp hP (ν - ν')
  have ⟨D, h₀, hDc, hDd⟩ := hc
  have hword (u : List ↥R.lieAlgebra) :
      Continuous (iteratedRightDerivative (R.coverOneParameter p) u c) :=
    iteratedRightDerivative_eq_witness _ D h₀ hDd u ▸ hDc u
  let term (uv : List ↥R.lieAlgebra × List ↥R.lieAlgebra)
      (z : ↥(P.inducedSmooth p τ ν) × R.coverMaximalCompact p) :=
    iteratedRightDerivative (R.coverOneParameter p) uv.1 c z.2.val •
      coverInducedSectionRightWord p P τ ν uv.2 z.1 z.2
  have hterm (uv) : Continuous (term uv) :=
    ((hword uv.1).comp (continuous_subtype_val.comp continuous_snd)).smul
      (((continuous_coverInducedSectionRightWord p P τ ν uv.2).comp continuous_fst).eval
        continuous_snd)
  have hsum (L : List (List ↥R.lieAlgebra × List ↥R.lieAlgebra)) :
      Continuous (fun z => (L.map (fun uv => term uv z)).sum) := by
    induction L with
    | nil => exact continuous_const
    | cons uv L ih => exact (hterm uv).add ih
  refine (hsum (productDerivativeWords w)).congr ?_
  intro z
  exact (hc.iteratedRightDerivative_smul z.1.property.1 w z.2.val).symm

end Langlands.Archimedean
