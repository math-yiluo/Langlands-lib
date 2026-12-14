import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! # Assembling tensor tests with a uniform adelic support bound -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj CompactlySupported NumberField

namespace Langlands.BaseChange.Unitary

open private exists_compact_coordinate_bound from Langlands.TraceFormula.AdelicFiniteSchwartzTensor

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {S : Finset (Langlands.Global.FinitePlace k)} (U : SimilitudeTensorLevel k G S)

local notation "V" => Langlands.Global.FinitePlace k
local notation "Gv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
local notation "A" => AdelicGroupPoints k G
local notation "Af" => FiniteAdelicGroupPoints k G
local notation "Ai" => InfiniteAdelicGroupPoints k G
local notation "levels" => fun v => (U.level v).toSubgroup

private local instance : MeasurableSpace Ai := borel _

private theorem SimilitudeTensorLevel.clopen_tail :
    IsClopen (finiteTensorTail k G S levels : Set Af) := by
  have ho : IsOpen (finiteTensorTail k G S levels : Set Af) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := (1 : Af))
    have he : (1 : Af) ∈ {x : Af | ∀ v, finiteTensorProjection k G v x ∈ U.level v} :=
      fun v => by rw [map_one]; exact (U.level v).one_mem
    exact Filter.mem_of_superset (U.openProduct.mem_nhds he) fun x hx v _ => hx v
  exact (⟨_, ho⟩ : OpenSubgroup Af).isClopen

/-- Assemble the adelic test from the archimedean function and the local tests. -/
def SimilitudeTensorTest.ofFactors (a : C_c(Ai, ℂ)) (b : ∀ v, SchwartzBruhat (Gv v))
    (hLevel : ∀ v (x y : U.level v) (z : Gv v), b v (x * z * y) = b v z)
    (hAway : ∀ v ∉ S, ∀ z, b v z = (U.level v : Set (Gv v)).indicator 1 z)
    (hConv : ∃ (m : ℕ) (u w : Fin m → C_c(Ai, ℂ)),
      ∀ x, a x = ∑ s, ∫ y, u s y * w s (y⁻¹ * x) ∂U.infiniteMeasure) :
    SimilitudeTensorTest k G U := by
  let t := finiteSchwartzTensor k G S levels U.clopen_tail U.compactProduct b
  let f : A → ℂ := fun x => a (infinite k G x) * t (finite k G x)
  have hf : Continuous f := (a.continuous.comp (infinite k G).continuous).mul
    (t.locallyConstant.continuous.comp (finite k G).continuous)
  have hc : HasCompactSupport f := by
    have hb : IsCompact (tsupport a ×ˢ tsupport (t : Af → ℂ)) :=
      a.hasCompactSupport.prod t.hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact
      (hb.image (split k G).symm.continuous) ?_
    intro x hx
    change a (infinite k G x) * t (finite k G x) ≠ 0 at hx
    exact ⟨split k G x, ⟨subset_tsupport _ (left_ne_zero_of_mul hx),
      subset_tsupport _ (right_ne_zero_of_mul hx)⟩, (split k G).symm_apply_apply _⟩
  refine ⟨a, b, ⟨⟨f, hf⟩, hc⟩, hLevel, hAway, ?_, hConv⟩
  intro x
  exact congrArg (a (infinite k G x) * ·)
    (finiteSchwartzTensor_apply_finite k G S levels U.clopen_tail U.compactProduct b x)

/-- The bound depends only on the archimedean and retained compact sets and
on the original product level. The tensor level may vary inside the retained set. -/
theorem SimilitudeTensorLevel.exists_compact_tensor_bound
    (B : Set Ai) (hB : IsCompact B) (C : ∀ v, Set (Gv v)) (hC : ∀ v ∈ S, IsCompact (C v)) :
    ∃ K : Set A, IsCompact K ∧ ∀ (W : SimilitudeTensorLevel k G S)
      (f : SimilitudeTensorTest k G W), (∀ v ∉ S, W.level v ≤ U.level v) →
        tsupport f.arch ⊆ B → (∀ v ∈ S, tsupport (f.atFinite v) ⊆ C v) → tsupport f.global ⊆ K := by
  obtain ⟨D, hD, h⟩ := exists_compact_coordinate_bound k G S levels U.compactProduct C hC
  have hk := (hB.prod hD).image (split k G).symm.continuous
  refine ⟨_, hk, ?_⟩
  intro W f hW ha hb
  apply closure_minimal _ hk.isClosed
  intro x hx
  change f.global x ≠ 0 at hx
  rw [f.tensor] at hx
  have ht := right_ne_zero_of_mul hx
  have hm := Set.mem_of_indicator_ne_zero ht
  rw [Set.indicator_of_mem hm] at ht
  refine ⟨split k G x, ⟨ha (subset_tsupport _ (left_ne_zero_of_mul hx)),
    h (finite k G x) ?_ ?_⟩, (split k G).symm_apply_apply _⟩
  · intro v hv
    rw [finiteTensorProjection_finite]
    exact hW v hv (hm v hv)
  · intro v hv
    rw [finiteTensorProjection_finite]
    exact hb v hv (subset_tsupport _ (fun he => ht (Finset.prod_eq_zero hv he)))

end Langlands.BaseChange.Unitary
