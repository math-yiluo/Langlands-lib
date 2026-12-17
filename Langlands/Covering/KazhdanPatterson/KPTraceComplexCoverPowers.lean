import Langlands.Covering.KazhdanPatterson.KPTraceComplexSymmetry
import Langlands.Covering.KazhdanPatterson.KPArchScaledTensor
import Langlands.Covering.KazhdanPatterson.KPTraceCoverPowers
import Langlands.Covering.KazhdanPatterson.KPTraceTensorOperator

/-! # Scaled symmetric covering powers on a product of archimedean groups -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure KTheory NumberField
open TraceFormula Hecke KPArchRadial KPArchRadial.ComplexPlace
open scoped Classical ComplexConjugate
attribute [local instance] trivialCoefficientAction

namespace KPArchRadial
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ] {f : ℕ → G → ℂ} {a : ℝ}

/-- The same symmetry is needed only on the two-fold convolution. -/
def HasSymmetricPowers (m : Measure G) (F : ℕ → G → ℂ) : Prop :=
  HasSphericalSymmetry (F 1) ∧ ∃ b, IsScaledPowerFamily m F b

/-- Multiplying each member by a positive scalar multiplies the convolution
scale by the same scalar. -/
theorem IsScaledPowerFamily.rescale (h : IsScaledPowerFamily μ f a) {d : ℝ} (hd : 0 < d) :
    IsScaledPowerFamily μ (fun j x => (d : ℂ) * f j x) (d * a) := by
  have hc : Continuous (fun x => (d : ℂ) * f 0 x) := continuous_const.mul h.2.1
  have hs : HasCompactSupport (fun x => (d : ℂ) * f 0 x) := h.2.2.1.mul_left
  refine ⟨mul_pos hd h.1,hc,hs,fun x => ?_,fun j => ?_⟩
  · simp only [h.2.2.2.1,map_mul,Complex.conj_ofReal]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [positiveConvolutionPower_succ μ hc hs, ih]
    funext x
    have he := h.convolution 0 j x
    rw [zero_add] at he
    calc
      _ = ((d : ℂ)^2 * ((↑(d*a) : ℂ)^j)) * convolutionIntegral μ (f 0) (f j) x := by
        rw [convolutionIntegral,convolutionIntegral, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [he,Pi.smul_apply,smul_eq_mul,pow_succ,Complex.ofReal_mul]; ring

theorem HasSymmetricPowers.rescale (h : HasSymmetricPowers μ f) {d : ℝ} (hd : 0 < d) :
    HasSymmetricPowers μ (fun j x => (d : ℂ) * f j x) := by
  obtain ⟨hs,a,ha⟩ := h
  exact ⟨hs.const_mul _,_,ha.rescale hd⟩
end

/-- Assemble the factors with product Haar measure, allowing any Borel
measurable space on the product. -/
theorem HasSymmetricPowers.tensor {ι : Type} [Fintype ι] {G : ι → Type}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (μ : ∀ i, Measure (G i)) [∀ i, IsHaarMeasure (μ i)] [∀ i, IsMulRightInvariant (μ i)]
    [∀ i, IsInvInvariant (μ i)] (f : ∀ i, ℕ → G i → ℂ) (h : ∀ i, HasSymmetricPowers (μ i) (f i)) :
    ∀ [MeasurableSpace (∀ i, G i)] [BorelSpace (∀ i, G i)],
    let F := fun (j : ℕ) (x : ∀ i, G i) => ∏ i, f i j (x i)
    ∃ (β : Measure (∀ i, G i)) (a : ℝ), IsHaarMeasure β ∧ IsInvInvariant β ∧
      IsScaledPowerFamily β F a ∧ KPTraceSmoothing β (F 1) := by
  intro m hm F
  have hb : @BorelSpace (∀ i, G i) _ MeasurableSpace.pi := by infer_instance
  have he : m = MeasurableSpace.pi := hm.measurable_eq.trans hb.measurable_eq.symm
  subst m
  choose a ha using fun i => (h i).2
  obtain ⟨d,_,hd⟩ := exists_scaled_tensor (MonoidHom.id (∀ i, G i)) μ (Measure.pi μ)
    isProperMap_id Function.surjective_id
  have hf := hd f F a ha (fun _ _ => rfl)
  exact ⟨Measure.pi μ,_,inferInstance,inferInstance,hf,
    (HasSphericalSymmetry.prod (fun i => (h i).1)).smoothing _ (hf.integrable 1)⟩
end KPArchRadial

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "B" => fun w => (C.datum.localCocycle w).Extension
local notation "I" => NumberField.InfinitePlace K
local notation "J" => ↥(kpArchimedeanPlaces K)
local notation "P" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val

/-- Positive renormalizations of the individual complex covering tests satisfy
the product power and smoothing requirements. -/
theorem complexCoverPowers [MeasurableSpace (GeneralLinear (r+1) ℂ)]
    [BorelSpace (GeneralLinear (r+1) ℂ)] (μ : Measure (GeneralLinear (r+1) ℂ)) [IsHaarMeasure μ]
    (U : ℕ → ∀ w, (C.datum.localCocycle w).Extension → ℂ)
    (R d : I → ℝ) (hd : ∀ v, 0 < d v)
    (hu : ∀ j (v : I) x, U j (.inr v) x = (d v : ℂ) *
      coverPower (IsTotallyComplex.isComplex v) C μ (R v) j x) :
    letI := C.topology
    letI := C.group
    ∀ [Fintype ↥(kpArchimedeanPlaces K)] [∀ w : V, MeasurableSpace ((B) w)]
      [∀ w : V, BorelSpace ((B) w)] [MeasurableSpace (P)] [BorelSpace (P)],
      ∃ (β : Measure (P)) (b : ℝ), IsHaarMeasure β ∧ C.CoverPowers β U b := by
  let := C.topology
  have := C.group
  intro _ _ _ _ _
  obtain ⟨_,_,_,ht,hs,hl,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let m : ∀ w : V, Measure ((B) w) := fun _ => haar
  have hm : ∀ w, IsHaarMeasure (m w) := fun _ => by unfold m; infer_instance
  have hμ (w : V) := kpTrace_local_cover_Haar C.datum C.proj w (m w)
  have : ∀ i : J, IsMulRightInvariant (m i.val) := fun i => (hμ i.val).2.1
  have : ∀ i : J, IsInvInvariant (m i.val) := fun i => (hμ i.val).2.2
  have h (i : J) : HasSymmetricPowers (m i.val) (fun j => U j i.val) := by
    obtain ⟨w,v,rfl⟩ := i
    let hv := IsTotallyComplex.isComplex v
    obtain ⟨a,ha⟩ := coverPower_scaled hv C μ (m (.inr v))
    have hf : HasSymmetricPowers (m (.inr v)) (coverPower hv C μ (R v)) :=
      ⟨coverPower_symmetry hv C μ _ 1,a,ha _⟩
    change HasSymmetricPowers _ (fun j => U j (.inr v))
    rw [show (fun j => U j (.inr v)) = _ from funext (fun j => funext (hu j v))]
    exact hf.rescale (hd v)
  obtain ⟨β,b,hβ,hb⟩ := HasSymmetricPowers.tensor (G := fun i : J => (B) i.val)
    (fun i => m i.val) (fun i j => U j i.val) h
  exact ⟨β,b,hβ,hb⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
