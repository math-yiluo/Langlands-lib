import Langlands.Endoscopy.Real.ProductRealRotationTraceWeight
import Langlands.Endoscopy.Real.ProductRealRotationTraceCutoff
import Langlands.Endoscopy.Real.ProductRealRotationTraceCommon

/-! # Bounds on sparse compact truncations detecting the prescribed trace -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open RealReductive RealReductive.RealReductiveGroup MeasureTheory Filter Set
open scoped RealReductive _root_.Topology
open EllipticPlanes CM Parameter Weil.Archimedean

private theorem bounded_iff {E : Type*} [SMul ℂ E] (s : Set E)
    (hs : ∀ (a : ℂ) (f : E), f ∈ s → a • f ∈ s)
    (T : E → ℂ) (hT : ∀ (a : ℂ) (f : E), T (a • f) = a * T f)
    (b : E → ℝ) (hb : ∀ (a : ℂ) (f : E), b (a • f) = ‖a‖ * b f)
    (D : E → ℕ → ℂ) (hd : ∀ f, Tendsto (D f) atTop (𝓝 (T f))) :
    (∃ B : ℝ, ∀ f ∈ s, ∃ᶠ n in atTop, ‖D f n‖ ≤ b f + B) ↔ ∀ f ∈ s, ‖T f‖ ≤ b f := by
  constructor
  · rintro ⟨B,hB⟩ f hf
    by_contra! h
    let z := (|B| + 1) / (‖T f‖ - b f)
    have hp : 0 < ‖T f‖ - b f := sub_pos.mpr h
    have hz : 0 < z := by unfold z; positivity
    have hz' : z * (‖T f‖ - b f) = |B| + 1 := div_mul_cancel₀ _ hp.ne'
    have he := le_of_tendsto_of_frequently (hd ((z : ℂ) • f)).norm (hB _ (hs _ _ hf))
    rw [hT,norm_mul,hb,Complex.norm_real,Real.norm_of_nonneg hz.le] at he
    linarith [le_abs_self B]
  · intro h
    refine ⟨1,fun f hf => Eventually.frequently ?_⟩
    exact ((hd f).norm.eventually (gt_mem_nhds (lt_of_le_of_lt (h f hf)
      (lt_add_one _)))).mono fun _ hn => le_of_lt hn

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {μ : Measure R.zeroGroup}

/-- Global estimates with an additive error and bounded discrepancy on supported tests.
The arbitrarily large indices may depend on the test and on which estimate is used. -/
def CutoffBounds (μ : Measure R.zeroGroup) (D : ℕ → R.zeroGroup → ℂ)
    (S : Set R.zeroGroup) (c : R.zeroGroup → ℂ) : Prop :=
  (∃ (w : R.zeroGroup → ℂ)
    (hw : ∀ f : TestFunction R 1, MemLp (fun y : R.zeroGroup => f.val y * w y) 2 μ)
    (C B : ℝ), ∀ f, ∃ᶠ n in atTop,
      ‖slicePairing μ (D n) f‖ ≤ C * ‖weightedSlice μ w hw f‖ + B) ∧
  ∃ B : ℝ, ∀ f ∈ sliceTests S, ∃ᶠ n in atTop,
    ‖slicePairing μ (D n) f - slicePairing μ c f‖ ≤ B

private theorem bounded_eq_iff {E : Type*} [SMul ℂ E] (s : Set E)
    (hs : ∀ (a : ℂ) (f : E), f ∈ s → a • f ∈ s)
    (T : E → ℂ) (hT : ∀ (a : ℂ) (f : E), T (a • f) = a * T f)
    (U : E → ℂ) (hU : ∀ (a : ℂ) (f : E), U (a • f) = a * U f)
    (D : E → ℕ → ℂ) (hd : ∀ f, Tendsto (D f) atTop (𝓝 (T f))) :
    (∃ B : ℝ, ∀ f ∈ s, ∃ᶠ n in atTop, ‖D f n - U f‖ ≤ B) ↔ ∀ f ∈ s, T f = U f := by
  have h := bounded_iff s hs (fun f => T f - U f)
    (fun a f => by rw [hT,hU,mul_sub])
    (fun _ => 0) (fun _ _ => (mul_zero _).symm)
    (fun f n => D f n - U f) (fun f => (hd f).sub tendsto_const_nhds)
  simpa only [zero_add,norm_le_zero_iff,sub_eq_zero] using h

theorem slicePairing_smul (c : R.zeroGroup → ℂ) (a : ℂ) (f : TestFunction R 1) :
    slicePairing μ c (a • f) = a * slicePairing μ c f := by
  change (∫ y : R.zeroGroup, a * f.val y * c y ∂μ) = a * ∫ y : R.zeroGroup, f.val y * c y ∂μ
  simp_rw [mul_assoc,integral_const_mul]

theorem smul_mem_sliceTests (S : Set R.zeroGroup) (a : ℂ) (f : TestFunction R 1)
    (hf : f ∈ sliceTests S) : a • f ∈ sliceTests S := by
  apply Set.Subset.trans (closure_mono ?_) hf
  intro y hy he
  apply hy
  change a * f.val y = 0
  exact mul_eq_zero_of_right _ he

theorem boundedDiscrepancy_iff (D : ℕ → R.zeroGroup → ℂ)
    (S : Set R.zeroGroup) (c : R.zeroGroup → ℂ) (T : TestFunction R 1 →ₗ[ℂ] ℂ)
    (hd : ∀ f, Tendsto (fun n => slicePairing μ (D n) f) atTop (𝓝 (T f))) :
    (∃ B : ℝ, ∀ f ∈ sliceTests S, ∃ᶠ n in atTop,
      ‖slicePairing μ (D n) f - slicePairing μ c f‖ ≤ B) ↔ ∀ f ∈ sliceTests S, T f = slicePairing μ c f := by
  exact bounded_eq_iff (E := TestFunction R 1) (sliceTests S) (smul_mem_sliceTests S)
    T (fun a f => map_smul T a f) (slicePairing μ c) (slicePairing_smul (μ := μ) c)
    (fun f n => slicePairing μ (D n) f) hd

theorem cutoffBounds_iff (hR : R.IsInnerType) (D : ℕ → R.zeroGroup → ℂ)
    (S : Set R.zeroGroup) (c : R.zeroGroup → ℂ) (T : TestFunction R 1 →ₗ[ℂ] ℂ)
    (hd : ∀ f, Tendsto (fun n => slicePairing μ (D n) f) atTop (𝓝 (T f))) :
    CutoffBounds μ D S c ↔ HasSliceDensity μ T ∧ ∀ f ∈ sliceTests S, T f = slicePairing μ c f := by
  rw [CutoffBounds,hasSliceDensity_iff_weightedSlice hR]
  apply and_congr
  · refine exists_congr fun w => exists_congr fun hw => exists_congr fun C => ?_
    have h := bounded_iff univ (fun _ _ _ => mem_univ _) T (fun a f => map_smul T a f)
      (fun f => C * ‖weightedSlice μ w hw f‖) (fun a f => by rw [map_smul,norm_smul,mul_left_comm])
      (fun f n => slicePairing μ (D n) f) hd
    simpa only [mem_univ,forall_true_left] using h
  · exact boundedDiscrepancy_iff D S c T hd

section Average

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape}
  {F : Frame R 𝔥 P s} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {α : ℤˣ →* MulAut G} (ha : Continuous (α (-1) : G → G))
  (X : F.OrientedClasses.{u,v,w} μ φ) (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  [μ.IsHaarMeasure] (V : UnitaryLift α X.out.val) {x : X.out.val.Space} (hx : x ≠ 0)
  (L : CompactExhaustion R.zeroGroup)

include V hx in
theorem cutoffBounds_iff_matchesLocalAverage (S : Set R.zeroGroup) (c : R.zeroGroup → ℂ)
    (k : TestFunction R 1) :
    CutoffBounds μ (fun n => cutoffCharacter α X (compact_zeroGroup hc ht) x k (L n)) S c ↔
      MatchesLocalAverage ha X x S c k := by
  let T := orientedTrace X V (-1) k • traceFunctional X V (-1)
  have he : traceAverage ha X x k = ⇑T := by
    rw [traceAverage_eq ha X V hc ht hx]
    rfl
  rw [MatchesLocalAverage,he]
  apply cutoffBounds_iff (connectedRealPointsInnerType A G R hc)
  rw [← he]
  exact tendsto_slicePairing_cutoffCharacter ha X hc ht k V hx L

include ha V hx in
theorem cutoffBounds_iff_existsUnique {S : Set R.zeroGroup} {c : R.zeroGroup → ℂ}
    (hS : IsOpen S) (hcont : ContinuousOn c S) {k : TestFunction R 1}
    (hk : k ∈ unitPairingTests μ S c) :
    CutoffBounds μ (fun n => cutoffCharacter α X (compact_zeroGroup hc ht) x k (L n)) S c ↔
      ∃! U : UnitaryLift α X.out.val, HasTraceRestriction X U S c :=
  (cutoffBounds_iff_matchesLocalAverage ha X hc ht V hx L S c k).trans
    (matchesLocalAverage_iff ha hc ht V hS hcont hx hk)

end Average

open EllipticCohomology TorusCocycle RotationDatum SignBlock
attribute [local instance] RotationDatum.galoisAction
universe r
variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape}
  {F : Frame R 𝔥 P s} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
namespace RotationModel
open EllipticCorner (alternating)
open EllipticClifford EllipticFrame EllipticKilling EllipticSpin
variable {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {d : ℝˣ} {e : Chart d z} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)
  {Y : FullSigns hn φ C} (ρ : RowExtensions.{u,v,w} F μ Y z)
  (hind : LinearIndependent ℝ F.form) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hP : R.IsCartanPositiveSystem 𝔥 P) [μ.IsHaarMeasure]
  {D : RealData.{r} s} {x : RealSum} (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (hφ : φ.Stable) {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n))

include hind hP h hx hφ B in
theorem existsUnique_realizesRegular_cutoff_iff (L : CompactExhaustion R.zeroGroup)
    {f : TestFunction R 1} (hf : f ∈ M.commonAverageTests E hm hm' C μ) :
    (∃! W, M.RealizesRegular E hm hm' ρ (C.shiftedWeight hn) W) ↔
      ∀ X : F.OrientedClasses.{u,v,w} μ φ, ∃ v : X.out.val.Space, v ≠ 0 ∧
        CutoffBounds μ (fun j => cutoffCharacter (M.mirrorAction E) X (compact_zeroGroup hc ht)
          v f (L j)) (M.regularLocus E hm hm')
          (M.regularSlice E hm hm' (C.shiftedWeight hn) (supportSigns hn z X).val) := by
  rw [M.existsUnique_realizesRegular_common_iff E hm hm' ρ hind hP h hx hφ B hf]
  obtain ⟨U⟩ := rowLifts_nonempty.{u,v,w,r} (C := C) (μ := μ) M E hm hm' hP hind h hx hφ
  refine forall_congr' fun X => exists_congr fun v => and_congr_right fun hv => ?_
  exact (cutoffBounds_iff_matchesLocalAverage (M.mirrorAction_continuous E hm hm' (-1))
    X hc ht (U X) hv L _ _ f).symm

end RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
