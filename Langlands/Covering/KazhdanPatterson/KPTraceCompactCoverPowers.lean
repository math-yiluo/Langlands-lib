import Langlands.Covering.KazhdanPatterson.KPTraceComplexCoverPowers
import Langlands.Covering.KazhdanPatterson.KPTraceCompactTensor

/-! # Local compact symmetry and the product power condition -/

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure KTheory NumberField
open Langlands.Analysis Langlands.TraceFormula KPArchRadial
open scoped Classical CompactlySupported
attribute [local instance] trivialCoefficientAction

namespace KPArchRadial
section Local
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [BorelSpace G]

/-- Scaled powers whose two-factor member has finite translate symmetry. -/
def HasCompactPowers (μ : Measure G) (f : ℕ → G → ℂ) : Prop :=
  HasCompactSymmetry (f 1) ∧ ∃ a, IsScaledPowerFamily μ f a

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {μ : Measure G} [μ.IsHaarMeasure] {f : ℕ → G → ℂ}

theorem HasCompactPowers.rescale (h : HasCompactPowers μ f) {d : ℝ} (hd : 0 < d) :
    HasCompactPowers μ (fun j x => (d : ℂ) * f j x) := by
  obtain ⟨hs,a,ha⟩ := h
  exact ⟨hs.const_mul _,_,ha.rescale hd⟩

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- The same change of Haar normalization applies to every scaled power family. -/
theorem exists_pullback_scale (e : H ≃ₜ* G) (ν : Measure H) [ν.IsHaarMeasure]
    (μ : Measure G) [μ.IsHaarMeasure] : ∃ d : ℝ, 0 < d ∧ ∀ (f : ℕ → G → ℂ) (a : ℝ),
      IsScaledPowerFamily μ f a → IsScaledPowerFamily ν (fun j x => f j (e x)) (d*a) := by
  let p := e.toMonoidHom
  obtain ⟨d,hd,h⟩ := exists_power_scale p ν μ e.toHomeomorph.isProperMap e.surjective
  refine ⟨d,hd,?_⟩
  intro f a hf
  let F : C_c(G, ℂ) := ⟨⟨f 0,hf.2.1⟩,hf.2.2.1⟩
  have he (g : C_c(G, ℂ)) : twistedPullback p 1 g = fun x => g (e x) := by
    funext x
    simp only [twistedPullback, MonoidHom.one_apply, Units.val_one, one_mul]
    rfl
  have hc : Continuous (twistedPullback p 1 F) := by
    rw [he]
    exact hf.2.1.comp e.continuous
  have hs : HasCompactSupport (twistedPullback p 1 F) := by
    rw [he]
    exact hf.2.2.1.comp_homeomorph e.toHomeomorph
  specialize h 1 F hc hs
  rw [he] at hc hs h
  refine ⟨mul_pos hd hf.1,hc,hs,fun x => ?_,fun j => ?_⟩
  · dsimp only
    rw [map_inv,hf.2.2.2.1]
  have ht : positiveConvolutionPower μ (f 0) j = compactlySupportedMulConvolutionPowers μ F j := by
    induction j with
    | zero => rw [positiveConvolutionPower_zero]; rfl
    | succ j ih => rw [positiveConvolutionPower_succ μ hf.2.1 hf.2.2.1, ih]; rfl
  funext x
  specialize h j x
  rw [he, ← ht, hf.2.2.2.2] at h
  exact h.trans (by simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow, mul_assoc])

theorem HasCompactPowers.comp (h : HasCompactPowers μ f) (e : H ≃ₜ* G) (ν : Measure H)
    [ν.IsHaarMeasure] : HasCompactPowers ν (fun j x => f j (e x)) := by
  obtain ⟨hs,a,ha⟩ := h
  obtain ⟨d,_,hd⟩ := exists_pullback_scale e ν μ
  exact ⟨hs.comp e,_,hd f a ha⟩
end Local

/-- The product has finite translate symmetry at index one and uses product Haar measure. -/
theorem HasCompactPowers.tensor {ι : Type} [Fintype ι] {G : ι → Type}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (μ : ∀ i, Measure (G i)) [∀ i, IsHaarMeasure (μ i)] [∀ i, IsMulRightInvariant (μ i)]
    [∀ i, IsInvInvariant (μ i)] (f : ∀ i, ℕ → G i → ℂ) (h : ∀ i, HasCompactPowers (μ i) (f i)) :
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
    (HasCompactSymmetry.prod (fun i => (h i).1)).smoothing _ (hf.integrable 1)⟩
end KPArchRadial

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "B" => fun w => (C.datum.localCocycle w).Extension
local notation "J" => ↥(kpArchimedeanPlaces K)
local notation "P" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val

theorem coverPowers_of_compact (U : ℕ → ∀ w, (C.datum.localCocycle w).Extension → ℂ) :
    letI := C.topology
    letI := C.group
    ∀ [Fintype ↥(kpArchimedeanPlaces K)] [∀ w : V, MeasurableSpace ((B) w)]
      [∀ w : V, BorelSpace ((B) w)] [MeasurableSpace (P)] [BorelSpace (P)]
      (μ : ∀ w : V, Measure ((B) w)) [∀ w, IsHaarMeasure (μ w)],
      (∀ v : InfinitePlace K, HasCompactPowers (μ (.inr v)) (fun j => U j (.inr v))) →
      ∃ (β : Measure (P)) (b : ℝ), IsHaarMeasure β ∧ C.CoverPowers β U b := by
  let := C.topology
  have := C.group
  intro _ _ _ _ _ μ _ h
  obtain ⟨_,_,_,ht,hs,hl,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have hμ (w : V) := kpTrace_local_cover_Haar C.datum C.proj w (μ w)
  have : ∀ i : J, IsMulRightInvariant (μ i.val) := fun i => (hμ i.val).2.1
  have : ∀ i : J, IsInvInvariant (μ i.val) := fun i => (hμ i.val).2.2
  have hi (i : J) : HasCompactPowers (μ i.val) (fun j => U j i.val) := by
    obtain ⟨w,v,rfl⟩ := i
    exact h v
  obtain ⟨β,b,hβ,hb⟩ := HasCompactPowers.tensor (G := fun i : J => (B) i.val)
    (fun i => μ i.val) (fun i j => U j i.val) hi
  exact ⟨β,b,hβ,hb⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
