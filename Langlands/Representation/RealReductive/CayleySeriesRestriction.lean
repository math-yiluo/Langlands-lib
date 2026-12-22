import Langlands.Representation.RealReductive.CayleySeriesVector
import Langlands.Representation.RealReductive.ReductiveRealizationDiscreteSeriesParameter
import Langlands.Representation.RealReductive.ComponentDiscreteSeries

/-! # Restriction of a discrete-series vector to an open subgroup -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Topology
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G H : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {R : RealReductiveGroup A G} (S : RealReductiveGroup A H)
  (f : H →* G) (hf : IsOpenEmbedding f)
set_option maxHeartbeats 2400000
local notation "G₀" => Subgroup.connectedComponentOfOne G
local notation "H₀" => Subgroup.connectedComponentOfOne H

/-- An open embedding identifies the two identity components. -/
def openEmbeddingComponentEquiv : H₀ ≃ₜ* G₀ := by
  let g := f.comp (H₀).subtype
  have hg : IsOpenEmbedding g := hf.comp S.isOpen_connectedComponentOfOne.isOpenEmbedding_subtypeVal
  have hle : g.range ≤ G₀ := by
    rintro _ ⟨x,rfl⟩
    have hx := hf.continuous.mapsTo_connectedComponent 1 x.property
    rw [map_one] at hx
    exact hx
  have hge : G₀ ≤ g.range := fun _ hx => IsClopen.connectedComponent_subset
    ⟨g.range.isClosed_of_isOpen hg.isOpen_range,hg.isOpen_range⟩ g.range.one_mem hx
  let j := g.codRestrict G₀ fun x => hle ⟨x,rfl⟩
  have hj : Function.Bijective j := by
    refine ⟨fun _ _ he => hg.injective (congrArg Subtype.val he),fun x => ?_⟩
    obtain ⟨y,hy⟩ := hge x.property
    exact ⟨y,Subtype.ext hy⟩
  let e := MulEquiv.ofBijective j hj
  refine { e with continuous_toFun := hg.continuous.subtype_mk _, continuous_invFun := ?_ }
  apply hg.isEmbedding.continuous_iff.mpr
  have hcomp : g ∘ e.symm = (Subtype.val : G₀ → G) :=
    funext fun x => congrArg Subtype.val (e.apply_symm_apply x)
  change Continuous (g ∘ e.symm)
  rw [hcomp]
  exact continuous_subtype_val

variable (R) (e : G ≃ₜ* H) (he : ∀ g, S.toUnits (e g) = R.toUnits g)

/-- Identifying the linear realizations preserves the ambient representative
of the trace-dual vector. -/
theorem corootVector_toUnitsEquiv {t : LieSubalgebra ℝ R.lieAlgebra}
    (ht : R.IsCartanSubalgebra t) (p : t →ₗ[ℝ] ℂ) :
    S.corootVector (R.subalgebraOfToUnitsEquiv S e he t) (R.cartanFormEquivOfToUnitsEquiv S e he t p) =
      R.subalgebraEquivOfToUnitsEquiv S e he t (R.corootVector t p) := by
  let b := R.subalgebraEquivOfToUnitsEquiv S e he t
  let q := R.cartanFormEquivOfToUnitsEquiv S e he t p
  have hv : S.IsCorootVector (R.subalgebraOfToUnitsEquiv S e he t) q (b (R.corootVector t p)) := by
    intro Y
    obtain ⟨Z,rfl⟩ := b.surjective Y
    change -traceForm ((b (R.corootVector t p)).val : A) ((b Z).val : A) = (q (b Z)).im
    rw [show q (b Z) = p Z from R.cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv S e he t p Z]
    exact R.isCorootVector_corootVector t (R.existsUnique_isCorootVector ht p).exists Z
  obtain ⟨_,_,hu⟩ := S.existsUnique_isCorootVector (R.isCartanSubalgebra_subalgebraOfToUnitsEquiv S e he t ht) q
  exact (hu _ (S.isCorootVector_corootVector _ ⟨_,hv⟩)).trans (hu _ hv).symm

variable {R} {σ : HilbertRepresentation.{v,w} G} {x : A}

/-- Pulling the coefficient back along an open embedding of compatible
linear realizations retains a connected series with the same vector. -/
theorem HasSeriesVector.pullbackAlong (hv : R.HasSeriesVector σ x)
    (hf' : ∀ h, R.toUnits (f h) = S.toUnits h) (hd : R.dagger = S.dagger) :
    S.HasSeriesVector (σ.pullbackAlong f hf.continuous) x := by
  obtain ⟨t,p,μ,π,hπ,hx,j,hj⟩ := hv
  let k := S.openEmbeddingComponentEquiv f hf
  have he' (g : G₀) : S.identityComponent.toUnits (k.symm g) = R.identityComponent.toUnits g := by
    rw [identityComponent_toUnits, ← hf', identityComponent_toUnits]
    exact congrArg (fun y : G₀ => R.toUnits (y : G)) (k.apply_symm_apply g)
  have hG : ConnectedSpace G₀ := Subtype.connectedSpace (isConnected_connectedComponent (x := (1 : G)))
  have hH : ConnectedSpace H₀ := Subtype.connectedSpace (isConnected_connectedComponent (x := (1 : H)))
  have hp := R.identityComponent.isDiscreteSeriesOfParameter_toUnitsEquiv S.identityComponent k.symm he' π hd hπ
  refine ⟨_,_,_,_,hp,?_,j,fun h y => hj (k h) y⟩
  rw [R.identityComponent.corootVector_toUnitsEquiv S.identityComponent k.symm he' hπ.1.1]
  exact hx

end Langlands.RealReductive.RealReductiveGroup
