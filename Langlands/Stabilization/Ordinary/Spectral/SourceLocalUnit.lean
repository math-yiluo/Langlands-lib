import Langlands.Stabilization.Ordinary.Spectral.SourceLocalTests
import Langlands.Stabilization.Ordinary.Spectral.SourceSection
import Langlands.Stabilization.Ordinary.Spectral.SourceTensor

/-! # Lifting the transfer unit to spectrally restricted source tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Local.Weighted Langlands.Hecke Langlands.HarishChandraSchwartz
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Component.pointTopology twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

universe r l w
namespace SourceFactor

variable (L : SourceFactor.{r,l}) (K : OpenSubgroup (rationalPoints L.X.G))
  (hK : IsCompact (K : Set (rationalPoints L.X.G)))

include hK in
private theorem compact_height (k : K) :
    (ordinaryChart L.X.D.reductive).linear (Additive.ofMul k.val) = 0 := by
  let D : HeightChart K ℤ := ⟨0, 0, IsLocallyConstant.const 0⟩
  have hc : IsCompact (D.kernel : Set K) := by
    rw [Subtype.isCompact_iff]
    convert hK using 1
    ext x
    exact ⟨fun ⟨y, _, he⟩ => he ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl, rfl⟩⟩
  exact zero_on_compact_height_kernel D (subgroupHeight (ordinaryChart L.X.D.reductive) K) hc k rfl

include hK in
/-- A bi-invariant central test only sees labels outside the level kernel. -/
theorem supported_of_level {f : L.C.compactTests} (hf : IsBiInvariant K.toSubgroup f.val.val)
    (ho : ∀ j ∉ L.s, ∀ y, L.ψ j y ∈ sourceLevelKernel.{r} L.C K) : f ∈ L.space := by
  apply mem_sourceSupported.mpr
  intro j hj y
  refine sourceLevelKernel_zero L.C K hK (f := sourceRepresentativeTest L.C L.hα f) ?_ (ho j hj y)
  have key (a b : K) (x : rationalPoints L.X.G) :
      sourceRepresentativeTest L.C L.hα f (a.val * x * b.val) = sourceRepresentativeTest L.C L.hα f x := by
    have hh : (ordinaryChart L.X.D.reductive).height (a.val * x * b.val) =
        (ordinaryChart L.X.D.reductive).height x := by
      simp only [HeightChart.height, ofMul_mul, map_add, L.compact_height K hK a, L.compact_height K hK b,
        zero_add, add_zero]
    rw [sourceRepresentativeTest_apply, sourceRepresentativeTest_apply, hf _ a.property _ b.property]
    unfold sourceHeightClass
    rw [hh]
  exact ⟨fun a x => by simpa using key a 1 x, fun b x => by simpa using key 1 b x⟩

namespace Identification

variable {F : Type} [Field F] [NumberField F] {p : FinitePlace F}
  {A : LocalTestData (.inr p : Place F)} {i : A.I} {L : SourceFactor.{r,l}}
  (e : L.Identification A i) (h : A.OpenLevel)

def level : OpenSubgroup (rationalPoints L.X.G) :=
  ⟨(A.K i).comap e.points.symm.toMulEquiv.toMonoidHom, (h i).1.preimage e.points.symm.continuous⟩

theorem compact_level : IsCompact (e.level h : Set (rationalPoints L.X.G)) := by
  have he : (e.level h : Set (rationalPoints L.X.G)) = e.points '' (A.K i : Set (A.C i).points) := by
    ext x
    exact ⟨fun hx => ⟨_, hx, e.points.apply_symm_apply x⟩, by
      rintro ⟨y, hy, rfl⟩
      change e.points.symm (e.points y) ∈ A.K i
      rwa [e.points.symm_apply_apply]⟩
  rw [he]
  exact (A.compact i).image e.points.continuous

private theorem unit_eval_eq {f : A.Test} (hf : A.IsUnitTest f) (x y : (A.C i).points)
    (he : ∀ z, A.embed i z * x ∈ A.K i ↔ A.embed i z * y ∈ A.K i) :
    A.eval i x f = A.eval i y f := by
  by_cases hx : ∃ z, A.embed i z * x ∈ A.K i
  · obtain ⟨z, hz⟩ := hx
    have eq := ((hf i).1 _ hz).trans ((hf i).1 _ ((he z).mp hz)).symm
    rw [A.eval_central, A.eval_central] at eq
    exact mul_left_cancel₀ (Units.ne_zero _) eq
  · have hy : ¬ ∃ z, A.embed i z * y ∈ A.K i := fun ⟨z, hz⟩ => hx ⟨z, (he z).mpr hz⟩
    exact (not_ne_iff.mp (mt ((hf i).2 x) hx)).trans (not_ne_iff.mp (mt ((hf i).2 y) hy)).symm

theorem unit_invariant {f : A.Test} (hf : A.IsUnitTest f) :
    IsBiInvariant (e.level h).toSubgroup (e.equiv.symm (f i)).val.val := by
  intro a ha b hb x
  obtain ⟨a, rfl⟩ := e.points.surjective a
  obtain ⟨b, rfl⟩ := e.points.surjective b
  obtain ⟨x, rfl⟩ := e.points.surjective x
  change e.points.symm (e.points a) ∈ A.K i at ha
  change e.points.symm (e.points b) ∈ A.K i at hb
  rw [e.points.symm_apply_apply] at ha hb
  rw [← map_mul, ← map_mul, e.symm_apply, e.symm_apply]
  apply unit_eval_eq hf
  intro z
  rw [← mul_assoc, ← mul_assoc, (A.central i z a).eq, mul_assoc a,
    Subgroup.mul_mem_cancel_right _ hb, Subgroup.mul_mem_cancel_left _ ha]

attribute [local instance] sourceSupportedGroup

theorem unit_mem [Subsingleton A.I] {f : A.Test} (hf : A.IsUnitTest f)
    (ho : ∀ j ∉ L.s, ∀ y, L.ψ j y ∈ sourceLevelKernel.{r} L.C (e.level h)) :
    f ∈ LinearMap.range e.single :=
  (e.single_range f).mpr (L.supported_of_level _ (e.compact_level h) (e.unit_invariant h hf) ho)

end Identification
end SourceFactor

namespace SourceProducts.TensorMaps

attribute [local instance] sourceSupportedGroup
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {D : DiscreteSystem.{w} G} {M : D.Level} {A : SourceProducts.{r,l} ↥M.finite}
  {B : PlaceTests F} {i : ∀ v : M.finite, (B (.inr v.val)).I}
  (e : ∀ v : M.finite, (A.atPlace v).Identification (B (.inr v.val)) (i v))

def ofComponents : A.TensorMaps B where
  finite v := (e v).single

/-- At old places use the full spectrum on a single component. At the
new good places it suffices to exclude only characters in the level kernel. -/
theorem ofComponents_covers {V : Finset (Place F)}
    (old : ∀ v : M.finite, Sum.inr v.val ∈ V →
      Subsingleton (B (.inr v.val)).I ∧ (A.atPlace v).s = Set.univ)
    (good : ∀ v : M.finite, Sum.inr v.val ∉ V → B.Good v.val)
    (outside : ∀ (v : M.finite) (hv : Sum.inr v.val ∉ V), ∀ j ∉ (A.atPlace v).s, ∀ y,
      (A.atPlace v).ψ j y ∈ sourceLevelKernel.{r} (A.atPlace v).C
        ((e v).level (good v hv).openLevel)) :
    (ofComponents e).Covers V := by
  intro v
  constructor
  · intro hv
    let := (old v hv).1
    exact (e v).single_surjective (old v hv).2
  · intro hv
    let := (good v hv).single
    exact (e v).unit_mem (good v hv).openLevel (B.unit_spec (good v hv)) (outside v hv)

end SourceProducts.TensorMaps
end Langlands.Stabilization.Ordinary.Spectral
