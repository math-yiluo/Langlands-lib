import Langlands.Stabilization.Geometric.LocalAuxiliaryCentral
import Langlands.Stabilization.Geometric.LocalDenseGerms
import Langlands.Stabilization.Geometric.HeightSupport
import Langlands.Stabilization.Local.AlmostCompactProof

/-! # Central height cuts on stable auxiliary tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local HarishChandraSchwartz TraceFormula.Ordinary AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Y : StableSpace F}
    {B : Type} [AddCommGroup B] (H : AuxiliaryHeight Y B)
    (Z : FullCentre Y) {R : Type*} (q : B → R) (U : Set R)

local notation "T" => centralSaturation H.chart Z.lifts q U

/-- Keep the heights which can be moved over `U` by a lift of the centre. -/
def ambientCut : Module.End ℂ H.tests :=
  ((H.chart.cut ((T).indicator 1)).comp H.tests.subtype).codRestrict _ fun f => by
    obtain ⟨K,hf⟩ := f.property.1
    let L : CompactOpenSubgroup (rationalPoints Y.J) :=
      ⟨K.1 ⊓ H.chart.kernel,K.2.inter_right H.chart.kernel.isClosed⟩
    refine ⟨⟨L,?_⟩,fun y => ?_⟩
    · intro k hk l hl x
      change H.chart.cut _ f.val (k * x * l) = H.chart.cut _ f.val x
      rw [HeightChart.cut_apply,H.chart.height_bi hk.2 hl.2,hf k hk.1 l hl.1,HeightChart.cut_apply]
    · rw [LinearMap.comp_apply,H.chart.cut_point]
      exact Submodule.smul_mem _ _ (f.property.2 y)

theorem ambientCut_apply (f : H.tests) (x : rationalPoints Y.J) :
    (H.ambientCut Z q U f).val x = (T).indicator 1 (H.chart.height x) * f.val x := rfl

theorem ambientCut_equivariant (f : H.tests) (hf : IsEquivariant Z.lifts Z.ζ f.val) :
    IsEquivariant Z.lifts Z.ζ (H.ambientCut Z q U f).val := by
  intro z x
  rw [ambientCut_apply,ambientCut_apply,height_mul_left,
    isCentralInvariant_indicator H.chart Z.lifts (add_mem_centralSaturation_iff H.chart Z.lifts q U),
    hf z x,mul_left_comm]

theorem ambientCut_slices (f : H.tests) (y : B) :
    H.slices (H.ambientCut Z q U f) y = (T).indicator (1 : B → ℂ) y • H.slices f y := by
  let g : Y.E.testSpace Y.S.χ := ⟨_,f.property.2 y⟩
  let g' : Y.E.testSpace Y.S.χ := ⟨_,(H.ambientCut Z q U f).property.2 y⟩
  change Y.tests.classOf g' = _ • Y.tests.classOf g
  refine Eq.trans ?_ (map_smul Y.tests.classOf ((T).indicator (1 : B → ℂ) y) g)
  apply congrArg Y.tests.classOf
  exact Subtype.ext (H.chart.cut_point f.val ((T).indicator 1) y)

/-- The support condition only needs to be verified on separating regular elements. -/
theorem ambientCut_preserves {Ω : Set (Regular Y.φ)} (sep : Separates Y Ω) (f : H.tests)
    (hs : ∀ i ∈ Ω, H.eval i (H.slices.rangeRestrict f) ≠ 0 → H.height (H.parameter.index i) ∈ (T)) :
    H.slices (H.ambientCut Z q U f) = H.slices f := by
  funext y
  rw [ambientCut_slices]
  by_cases hy : y ∈ (T)
  · rw [Set.indicator_of_mem hy,Pi.one_apply,one_smul]
  rw [Set.indicator_of_notMem hy,zero_smul]
  apply sep
  intro i hi
  rw [map_zero]
  change 0 = Y.tests.eval i ((H.slices.rangeRestrict f).val y)
  erw [H.eval_slice (H.slices.rangeRestrict f) y i]
  split
  · next e => exact (not_ne_iff.mp fun h => hy (e ▸ hs i hi h)).symm
  rfl

/-- A full height refining the chart retains almost compactness under this cut. -/
theorem ambientCut_ac [TotallyDisconnectedSpace (rationalPoints Y.J)]
    {A : Type} [AddCommGroup A] (D : HeightChart (rationalPoints Y.J) A)
    (hd : ∀ x y, D.height x = D.height y → H.chart.height x = H.chart.height y)
    (f : H.tests) (hf : f.val ∈ D.ac) : (H.ambientCut Z q U f).val ∈ D.ac := by
  refine ⟨(H.ambientCut Z q U f).property.1,fun y => ?_⟩
  let S := D.height '' (H.chart.height ⁻¹' (T))
  have e (x : rationalPoints Y.J) : D.height x ∈ S ↔ H.chart.height x ∈ (T) := by
    constructor
    · rintro ⟨w,hw,he⟩
      exact hd w x he ▸ (show H.chart.height w ∈ (T) from hw)
    exact fun h => ⟨x,h,rfl⟩
  have he : (H.ambientCut Z q U f).val = D.cut (S.indicator 1) f.val := by
    funext x
    simp only [ambientCut_apply,HeightChart.cut_apply,Set.indicator,e]
    split <;> rfl
  rw [he,D.cut_point]
  exact Submodule.smul_mem _ _ (hf.2 y)

/-- A single projected slice is compact modulo the kernel. -/
theorem slice_support (f : H.tests) (y : B) :
    ∃ C : Set (rationalPoints Y.J), IsCompact C ∧
      tsupport f.val ∩ H.chart.height ⁻¹' {y} ⊆ (Y.E.project.ker : Set _) * C := by
  let g : Y.E.testSpace Y.S.χ := ⟨_,f.property.2 y⟩
  obtain ⟨C,hC,hg⟩ := kernel_support (Y := Y) g
  refine ⟨C,hC,Set.Subset.trans ?_ hg⟩
  have hloc : IsLocallyConstant H.chart.height := H.chart.loc.comp fun a => H.chart.origin + a
  rw [inter_comm]
  refine ((hloc.isOpen_fiber y).inter_closure).trans (closure_mono ?_)
  rintro x ⟨hx,h⟩
  change HeightChart.point y (H.chart.height x) * f.val x ≠ 0
  simpa [HeightChart.point,show H.chart.height x = y from hx] using h

/-- Only finitely many projected slices must meet any joint bound for the
central-invariant global height `p` and the local ambient height `q`. -/
theorem ambientCut_support {A : Type*} [TopologicalSpace A] (p : B → A)
    (hz : ∀ (z : Z.lifts) y, p (y + H.chart.linear (Additive.ofMul z.val)) = p y)
    (hfin : ∀ K : Set A, IsCompact K →
      (Set.range H.chart.height ∩ (p ⁻¹' K ∩ q ⁻¹' U)).Finite)
    (f : H.tests) (hf : IsEquivariant Z.lifts Z.ζ f.val) :
    (H.ambientCut Z q U f).val ∈ heightSupport Z.lifts (p ∘ H.chart.height) := by
  rw [mem_heightSupport]
  intro K hK
  choose C hC hc using H.slice_support f
  refine ⟨_,(hfin K hK).isCompact_biUnion (fun y _ => hC y),?_⟩
  have hloc : IsLocallyConstant H.chart.height := H.chart.loc.comp fun a => H.chart.origin + a
  have hs : tsupport (H.ambientCut Z q U f).val ⊆ tsupport f.val ∩ H.chart.height ⁻¹' (T) := by
    apply closure_minimal _ ((isClosed_tsupport _).inter
      (show IsClosed (H.chart.height ⁻¹' (T)) from ⟨hloc (T)ᶜ⟩))
    intro x hx
    rw [Function.mem_support,ambientCut_apply] at hx
    exact ⟨subset_tsupport _ (right_ne_zero_of_mul hx),show H.chart.height x ∈ (T) from
      Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hx)⟩
  rintro x ⟨hx,hk⟩
  obtain ⟨hu,z,hz'⟩ := hs hx
  let y := H.chart.height (z.val * x)
  have hy : y ∈ Set.range H.chart.height ∩ (p ⁻¹' K ∩ q ⁻¹' U) := by
    refine ⟨⟨_,rfl⟩,?_⟩
    unfold y
    rw [height_mul_left,Set.mem_inter_iff,Set.mem_preimage,hz]
    exact ⟨hk,hz'⟩
  obtain ⟨a,ha,b,hb,hab⟩ := hc y ⟨mul_mem_tsupport hf z hu,rfl⟩
  have ha' : a ∈ Z.lifts := by
    change Y.E.project a ∈ Z.Z
    rw [MonoidHom.mem_ker.mp ha]
    exact Z.Z.one_mem
  exact ⟨z.val⁻¹ * a,Z.lifts.mul_mem (Z.lifts.inv_mem z.property) ha',b,
    Set.mem_iUnion₂.mpr ⟨y,hy,hb⟩,by
      change z.val⁻¹ * a * b = x
      change a * b = z.val * x at hab
      rw [mul_assoc,hab,inv_mul_cancel_left]⟩

end Langlands.Stabilization.Geometric.AuxiliaryHeight
