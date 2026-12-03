import Langlands.AbelianScheme.ComplexExponentialStatement
import Langlands.AbelianScheme.AlgClosedPointDivisibility
import Langlands.AlgebraicGeometry.PointTopology.LocalFieldProperPointProofs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Separation.Connected

/-! # Topological properties of the complex exponential -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.PointTopology

attribute [local instance] complexPointTopology

/-- The actual scheme point topology makes the complex points a topological group. -/
theorem complexPoints_isTopologicalAddGroup (A : AbelianScheme ComplexBase) :
    IsTopologicalAddGroup (ComplexPoints A) := by
  let := rationalSchemeTopology ℂ A.X
  refine { continuous_add := ?_, continuous_neg := ?_ }
  · let := rationalSchemeTopology ℂ (A.X ⊗ A.X)
    exact (continuous_rationalSchemePointMap ℂ (μ[A.X])).comp
      (continuous_rationalSchemePointPair ℂ A.X A.X)
  · exact continuous_rationalSchemePointMap ℂ (ι[A.X])

/-- Properness makes the actual complex point space compact. -/
theorem complexPoints_compactSpace (A : AbelianScheme ComplexBase) :
    CompactSpace (ComplexPoints A) := by
  let := rationalSchemeTopology ℂ A.X
  let := schemePointTopology ℂ A.X ℂ
  have hn : ¬ DiscreteTopology ℂ := by
    intro h
    let := h
    exact zero_ne_one (PreconnectedSpace.trivial_of_discrete (X := ℂ).elim 0 1)
  let : CompactSpace (RingPoint ℂ A.X ℂ) :=
    (localFieldProperPointProperties_proof ℂ hn).2 A.X
  exact (rationalSchemePointHomeomorph ℂ A.X).symm.surjective.compactSpace
    (rationalSchemePointHomeomorph ℂ A.X).symm.continuous

/-- Positive integer multiplication is surjective on the actual complex points. -/
theorem complexPoints_surjective_nsmul (A : AbelianScheme ComplexBase) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun p : ComplexPoints A => n • p) := by
  intro p
  obtain ⟨q, hq⟩ :=
    algClosedPointDivisibility ComplexBase A ℂ (𝟙 _) n (Nat.cast_ne_zero.mpr hn.ne') p.toMul
  exact ⟨Additive.ofMul q, hq⟩

end Langlands.AbelianScheme

namespace Langlands.Geometry.Manifold

variable {E G : Type*} [NormedAddCommGroup E] [AddCommGroup G] [TopologicalSpace G]

/-- An open subgroup of a compact divisible abelian group is the whole group. -/
theorem surjective_of_open_range_of_divisible [IsTopologicalAddGroup G] [CompactSpace G]
    (f : E →+ G) (hf : IsOpenMap f)
    (hdiv : ∀ n : ℕ, 0 < n → Function.Surjective (fun g : G => n • g)) :
    Function.Surjective f := by
  let S := f.range
  have : Finite (G ⧸ S) := S.quotient_finite_of_isOpen hf.isOpen_range
  let n := Nat.card (G ⧸ S)
  have hn : 0 < n := Nat.card_pos
  intro x
  obtain ⟨y, rfl⟩ := hdiv n hn x
  have hy : (QuotientAddGroup.mk' S) (n • y) = 0 := by
    rw [map_nsmul]
    exact card_nsmul_eq_zero'
  exact (QuotientAddGroup.eq_zero_iff _).1 hy

/-- A homomorphism equal to a local homeomorphism around zero is continuous and open. -/
theorem continuous_isOpenMap_of_eventuallyEq [IsTopologicalAddGroup G]
    (f : E →+ G) (e : OpenPartialHomeomorph E G)
    (he : (0 : E) ∈ e.source) (h : f =ᶠ[𝓝 0] e) : Continuous f ∧ IsOpenMap f := by
  have hmap : Filter.map f (𝓝 0) = 𝓝 (0 : G) := by
    exact (Filter.map_congr h).trans ((e.map_nhds_eq he).trans
      (congrArg nhds ((Filter.EventuallyEq.eq_of_nhds h).symm.trans (map_zero f))))
  exact ⟨continuous_of_tendsto_nhds_zero f hmap.le,
    IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr hmap.ge⟩

/-- Local injectivity at zero makes the integer submodule of periods discrete. -/
theorem discreteTopology_ker_of_eventuallyEq (f : E →+ G) (e : OpenPartialHomeomorph E G)
    (he : (0 : E) ∈ e.source) (h : f =ᶠ[𝓝 0] e) :
    DiscreteTopology f.ker.toIntSubmodule := by
  let K := f.ker.toIntSubmodule
  change DiscreteTopology K
  rw [discreteTopology_iff_isOpen_singleton_zero]
  obtain ⟨U, hU, hUo, hU0⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (e.open_source.mem_nhds he) h)
  have hEq : (fun x : K => (x : E)) ⁻¹' U = ({0} : Set K) := by
    ext x
    constructor
    · intro hx
      have hx' : (x : E) ∈ e.source ∧ f x = e x := hU hx
      have hzero : (0 : E) ∈ e.source ∧ f 0 = e 0 := hU hU0
      have hm : f (x : E) = 0 := x.property
      have heq : e (x : E) = e 0 := hx'.2.symm.trans (hm.trans ((map_zero f).symm.trans hzero.2))
      exact Set.mem_singleton_iff.mpr (Subtype.ext (e.injOn hx'.1 hzero.1 heq))
    · rintro hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hU0
  rw [← hEq]
  exact hUo.preimage continuous_subtype_val

/-- A quotient onto a compact group has periods spanning the real model space. -/
theorem isZLattice_ker_of_isQuotientMap [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompactSpace G] (f : E →+ G) (hf : IsQuotientMap f)
    [DiscreteTopology f.ker.toIntSubmodule] : IsZLattice ℝ f.ker.toIntSubmodule := by
  constructor
  by_contra hn
  let W := Submodule.span ℝ (f.ker.toIntSubmodule : Set E)
  have hW : W < ⊤ := lt_top_iff_ne_top.mpr hn
  obtain ⟨L, hL, hWL⟩ := W.exists_le_ker_of_lt_top hW
  have hker : f.ker ≤ L.toAddMonoidHom.ker := fun x hx =>
    hWL (Submodule.subset_span (show x ∈ (f.ker.toIntSubmodule : Set E) from hx))
  let e := QuotientAddGroup.quotientKerEquivOfSurjective f hf.surjective
  let g : G → ℝ := QuotientAddGroup.lift f.ker L.toAddMonoidHom hker ∘ e.symm
  have hcomp : g ∘ f = L := by
    funext x
    change QuotientAddGroup.lift f.ker L.toAddMonoidHom hker (e.symm (f x)) = L x
    rw [show e.symm (f x) = QuotientAddGroup.mk x from e.symm_apply_apply (QuotientAddGroup.mk x)]
    rfl
  have hg : Continuous g := hf.continuous_iff.mpr (hcomp ▸ L.continuous_of_finiteDimensional)
  have hs : Function.Surjective g := hcomp ▸ L.surjective_of_ne_zero hL |>.of_comp
  have : CompactSpace ℝ := hs.compactSpace hg
  exact (NormedSpace.unbounded_univ ℝ ℝ) isCompact_univ.isBounded

end Langlands.Geometry.Manifold
