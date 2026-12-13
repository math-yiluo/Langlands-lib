import Langlands.Representation.RealReductive.AdjointSpinCoverReductionStatement
import Langlands.Representation.RealReductive.CompactCartan
import Langlands.Representation.RealReductive.InductionRepresentation
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Instances.Shrink
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Basic

/-! # Restricting an adjoint lift to a connected covering group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w z

private theorem small_of_finite_kernel {H : Type w} {G : Type v} [Group H] [Group G]
    (p : H →* G) (hs : Function.Surjective p) (hf : (p.ker : Set H).Finite) :
    Small.{v} H := by
  choose a ha using hs
  let : Fintype p.ker := hf.fintype
  let e := Fintype.equivFin p.ker
  let b (x : H) : p.ker := ⟨(a (p x))⁻¹ * x, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ha, inv_mul_cancel]⟩
  apply small_of_injective (f := fun x => (p x, e (b x)))
  intro x y he
  have hp : p x = p y := congrArg Prod.fst he
  have hb : b x = b y := e.injective (congrArg Prod.snd he)
  have he' : (a (p x))⁻¹ * x = (a (p y))⁻¹ * y := congrArg Subtype.val hb
  rw [hp] at he'
  exact mul_left_cancel he'

variable {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {K : Type z} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

private def pullRealization (S : RealReductiveGroup B H) (e : K ≃* H)
    (he : Topology.IsEmbedding e) : RealReductiveGroup B K where
  dagger := S.dagger
  dagger_isPositive := S.dagger_isPositive
  toUnits := S.toUnits.comp e.toMonoidHom
  isEmbedding := S.isEmbedding.comp he
  equations := S.equations
  equations_le := S.equations_le
  hull := S.hull
  mem_hull := S.mem_hull
  dagger_mem_hull := S.dagger_mem_hull
  range_le := by
    rintro _ ⟨x, rfl⟩
    exact S.toUnits_mem_hull (e x)
  isOpen_range := by
    have hr : (S.toUnits.comp e.toMonoidHom).range = S.toUnits.range := by
      ext g
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨e x, rfl⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨x, rfl⟩ := e.surjective y
        exact ⟨x, rfl⟩
    rw [hr]
    exact S.isOpen_range
  dagger_mem_range x := by
    obtain ⟨y, hy⟩ := S.dagger_mem_range (e x)
    obtain ⟨z, rfl⟩ := e.surjective y
    exact ⟨z, hy⟩

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem connected_reduction (R : RealReductiveGroup A G) [ConnectedSpace G]
    (S : RealReductiveGroup B H) (p : H →* G) (hc : Continuous p)
    (hs : Function.Surjective p) (hf : (p.ker : Set H).Finite)
    (hz : p.ker ≤ Subgroup.center H) (hk : R.maximalCompact.comap p = S.maximalCompact) :
    ∃ (L : Type v) (_ : Group L) (_ : TopologicalSpace L) (_ : IsTopologicalGroup L)
      (T : RealReductiveGroup B L) (i : L →* H),
      ConnectedSpace L ∧ IsFiniteCentralCover (p.comp i) ∧
      R.maximalCompact.comap (p.comp i) = T.maximalCompact ∧ Continuous i := by
  have := R.t2Space
  have := R.locallyCompactSpace
  have := S.t2Space
  have := S.locallyCompactSpace
  have := S.secondCountableTopology
  have : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
  have ho := p.isOpenMap_of_sigmaCompact hs hc
  have hloc := ((ho.isQuotientMap hc hs).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    hf.isDiscrete).isCoveringMap.isLocalHomeomorph
  let U := Subgroup.connectedComponentOfOne H
  have him : (U.map p : Set G) = Set.univ := by
    have h : IsOpen (U.map p : Set G) := ho _ S.isOpen_connectedComponentOfOne
    exact IsClopen.eq_univ ⟨(U.map p).isClosed_of_isOpen h, h⟩ ⟨1, (U.map p).one_mem⟩
  let : Small.{v} H := small_of_finite_kernel p hs hf
  let : Small.{v} U := small_of_injective (f := U.subtype) Subtype.val_injective
  let L := Shrink.{v} U
  let e : L ≃* U := Shrink.mulEquiv
  let f : L ≃ₜ U := (Shrink.homeomorph U).symm
  have he : Topology.IsEmbedding e := f.isEmbedding
  let : IsTopologicalGroup L := he.isInducing.isTopologicalGroup e
  let T := pullRealization S.identityComponent e he
  let i := U.subtype.comp e.toMonoidHom
  have hi : Topology.IsOpenEmbedding i := by
    refine ⟨Topology.IsEmbedding.subtypeVal.comp he, ?_⟩
    have hr : Set.range i = (U : Set H) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (e y).property
      · intro hx
        obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
        exact ⟨y, congrArg Subtype.val hy⟩
    rw [hr]
    exact S.isOpen_connectedComponentOfOne
  refine ⟨L, inferInstance, inferInstance, inferInstance, T, i, ?_, ?_, ?_, hi.continuous⟩
  · exact f.connectedSpace_iff.mpr (Subtype.connectedSpace (isConnected_connectedComponent
      (x := (1 : H))))
  · refine ⟨?_, hloc.comp hi.isLocalHomeomorph,
      (show (i ⁻¹' (p.ker : Set H)).Finite from hf.preimage hi.injective.injOn), ?_⟩
    · intro g
      have hg : g ∈ (U.map p : Set G) := him.symm ▸ Set.mem_univ _
      obtain ⟨x, hx, rfl⟩ := hg
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      exact ⟨y, congrArg p (congrArg Subtype.val hy)⟩
    · intro x hx
      apply Subgroup.mem_center_iff.mpr
      intro y
      apply hi.injective
      rw [map_mul, map_mul]
      exact Subgroup.mem_center_iff.mp (hz (show i x ∈ p.ker from hx)) (i y)
  · ext x
    change p (i x) ∈ R.maximalCompact ↔ x ∈ T.maximalCompact
    change i x ∈ R.maximalCompact.comap p ↔ _
    rw [hk, S.mem_maximalCompact_iff_dagger_mul_self, T.mem_maximalCompact_iff_dagger_mul_self]
    rfl

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Restrict the projection and Clifford homomorphism along the same open embedding. -/
theorem adjointSpinCoverReduction (R : RealReductiveGroup A G)
    (B : Type u) [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    (H : Type (max u v)) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (S : RealReductiveGroup B H) (p : H →* G)
    (j : H →* CliffordAlgebra R.lieAlgebraTraceForm.toQuadraticMap) :
    AdjointSpinCoverReductionStatement R B H S p j := by
  let Q := R.lieAlgebraTraceForm.toQuadraticMap
  let := moduleTopology ℝ (CliffordAlgebra Q)
  intro hc hs hf hz hk hj hJ hG
  obtain ⟨L, gL, tL, topL, T, i, hL, hcov, hK, hi⟩ :=
    connected_reduction R S p hc hs hf hz hk
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    L, gL, tL, topL, T, p.comp i, j.comp i, hL, hcov, hK, hj.comp hi, fun x => hJ (i x)⟩

end Langlands.RealReductive
