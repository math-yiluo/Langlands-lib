import Langlands.Stabilization.Ordinary.Spectral.SourceLocalUnit
import Langlands.Stabilization.Ordinary.Spectral.SourceTensorCoverage
import Langlands.Stabilization.Geometric.LeviStableHeights

/-! # Refining by exactly one new finite place beyond the original set -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open scoped Classical
open Filter Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.SourceProducts

open DiscreteInduction DiscreteCoverage RealizedLevels RealizedLevels.Discrete
attribute [local instance] sourceSupportedGroup RationalTest.component_affine
  RationalTest.component_finiteType DiscreteCoverage.componentAffineHom

universe w r l
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {D : DiscreteSystem.{w} G}
  {Lv : TransferLevels G} {L : D.Level} {V E : Finset (Place F)}

/-- A compatible refinement with only one place outside `V`. -/
structure AuxiliaryLevel (Lv : TransferLevels G) (L : D.Level) (V : Finset (Place F)) where
  M : D.Level
  refines : Refines L M
  compat : CompatibleLevel Lv M
  fit : (coordinates Lv D.ζ).Fits M M.V
  aux : M.finite
  fresh : Sum.inr aux.val ∉ V
  places : M.V = insert (Sum.inr aux.val) V
  good : (Lv.tests D.ζ).Good aux.val

namespace TensorLevels

theorem mono (H : TensorLevels D Lv E) (h : E ⊆ V) : TensorLevels D Lv V :=
  ⟨H.arch, fun p hp => H.integral p (fun he => hp (h he)),
    fun p hp => H.good p (fun he => hp (h he))⟩

/-- Every sufficiently large set admits insertion of any one additional
finite place, keeping the spherical and central data of `L`. -/
theorem insert_level (H : TensorLevels D Lv E) (L : D.Level) :
    ∃ W : Finset (Place F), E ∪ L.V ⊆ W ∧ ∀ V : Finset (Place F), W ⊆ V →
      ∀ p : FinitePlace F, Sum.inr p ∉ V → ∃ X : AuxiliaryLevel Lv L V, X.aux.val = p := by
  obtain ⟨N, _, _, hn⟩ := H.cofinal L E
  obtain ⟨W, hw⟩ := eventually_atTop.1 ((eventually_compatible (Lv := Lv) L
    (fun i => ⟨N.test i, hn i⟩)).and (eventually_discreteLevel L (fun _ => 0)))
  refine ⟨E ∪ L.V ∪ W, Finset.subset_union_left, fun V hv p hp => ?_⟩
  obtain ⟨hc, M, hm, r₀, _⟩ := hw (insert (Sum.inr p) V)
    ((Finset.subset_union_right.trans hv).trans (Finset.subset_insert _ _))
  have hpm : Sum.inr p ∈ M.V := hm.symm ▸ Finset.mem_insert_self _ _
  have hg := H.good p (fun he => hp (hv (Finset.mem_union_left _ (Finset.mem_union_left _ he))))
  exact ⟨⟨M, r₀, hc M hm r₀, fits D (fitsStatement F G D.Z D.ζ Lv) H.arch M,
    ⟨p, (M.finite_spec p).mpr hpm⟩, hp, hm, hg⟩, rfl⟩

end TensorLevels

namespace AuxiliaryLevel

variable (X : AuxiliaryLevel Lv L V)

theorem subset : V ⊆ X.M.V := X.places.symm ▸ Finset.subset_insert _ _

theorem outside {v : X.M.finite} (hv : Sum.inr v.val ∉ V) : v = X.aux := by
  have h := (X.M.finite_spec _).mp v.property
  rw [X.places, Finset.mem_insert] at h
  exact Subtype.ext (Sum.inr.inj (h.resolve_right hv))

/-- The only spectral restriction on the local test spaces is at the
auxiliary place. The label set there must include all rows detected by
its compact open level. -/
structure Factors (X : AuxiliaryLevel Lv L V) where
  A : SourceProducts.{r,l} ↥X.M.finite
  place : A.aux = X.aux
  index : ∀ v : X.M.finite, (G.localGroup (.inr v.val)).Index
  identify : ∀ v, (A.atPlace v).Identification (Lv.tests D.ζ (.inr v.val)) (index v)
  full : ∀ v, v ≠ X.aux → (A.atPlace v).s = Set.univ
  excluded : ∀ j ∉ (A.atPlace X.aux).s, ∀ y, (A.atPlace X.aux).ψ j y ∈
    sourceLevelKernel.{r} (A.atPlace X.aux).C ((identify X.aux).level X.good.openLevel)

namespace Factors

variable {X} (Y : X.Factors.{w,r,l})

def maps : Y.A.TensorMaps (Lv.tests D.ζ) := TensorMaps.ofComponents Y.identify

theorem covers : Y.maps.Covers V := by
  have good : ∀ v : X.M.finite, Sum.inr v.val ∉ V → (Lv.tests D.ζ).Good v.val := by
    intro v hv
    rw [X.outside hv]
    exact X.good
  refine TensorMaps.ofComponents_covers Y.identify (fun v hv =>
    ⟨G.finite_index_subsingleton _, Y.full v (fun he => X.fresh (he ▸ hv))⟩) good ?_
  intro v hv
  obtain rfl := X.outside hv
  exact Y.excluded

end Factors
end AuxiliaryLevel

/-- Simultaneous coverage when only the auxiliary factor is restricted.
The place may be chosen from any infinite set. -/
theorem TensorLevels.single_coverage (H : TensorLevels D Lv E) (L : D.Level)
    {J : Type*} [Fintype J] (f : J → L.Tests) {S : Set (FinitePlace F)} (hs : S.Infinite) :
    ∃ V : Finset (Place F), E ∪ L.V ⊆ V ∧ ∃ X : AuxiliaryLevel Lv L V, X.aux.val ∈ S ∧
      ∀ Y : X.Factors.{w,r,l}, ∀ j,
        X.refines.enlarge (f j) ∈ Submodule.span ℂ (Set.range (Y.maps.product X.fit)) := by
  obtain ⟨W, hw, hW⟩ := H.insert_level L
  obtain ⟨V, hv, hf⟩ := (H.mono (Finset.subset_union_left.trans hw)).coverage.{w,r,l} L f
  have hi : (Sum.inr '' S : Set (Place F)).Infinite := hs.image Sum.inr_injective.injOn
  obtain ⟨_, ⟨p, hp, rfl⟩, hnew⟩ := hi.exists_notMem_finset V
  have hwv : W ⊆ V := Finset.subset_union_left.trans hv
  obtain ⟨X, he⟩ := hW V hwv p hnew
  exact ⟨V, hw.trans hwv, X, he.symm ▸ hp, fun Y =>
    hf X.M X.refines X.fit X.subset X.compat Y.maps Y.covers⟩

end Langlands.Stabilization.Ordinary.Spectral.SourceProducts
