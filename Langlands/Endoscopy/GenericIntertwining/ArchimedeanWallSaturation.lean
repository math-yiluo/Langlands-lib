import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallExtension
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPullback
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylSmooth

/-! # A continued operator family on the union of regular wall fibers -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Manifold _root_.Topology

namespace Langlands.Analysis.Meromorphic

/-- Extend the same local clearing identities across an enlargement of the
regular set on which the new scalar representative is holomorphic. -/
theorem IsMeromorphicOn.enlarge_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U V : Set E} {f g : E → ℂ} (hf : IsMeromorphicOn 𝓘(ℂ, E) f U)
    (huv : U ⊆ V) (ho : IsOpen V) (hg : DifferentiableOn ℂ g V) (he : EqOn g f U) :
    IsMeromorphicOn 𝓘(ℂ, E) g V := by
  refine ⟨ho, hf.2.1.mono huv, isHolomorphicOn_iff_differentiableOn_scalar.mpr hg, fun x => ?_⟩
  obtain ⟨W, hw, hc, hx, d, n, hd, hne, hn, h⟩ := hf.2.2.2 x
  refine ⟨W, hw, hc, hx, d, n, hd, hne, hn, fun t ht => ?_⟩
  have : (𝓝[U] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hf.2.1 t)
  have h₁ := hd.differentiableOn.continuousOn.continuousAt (hw.mem_nhds ht.2)
  have h₂ := hg.continuousOn.continuousAt (ho.mem_nhds ht.1)
  have h₃ := (isHolomorphicOn_iff_differentiableOn_scalar.mp hn).continuousOn.continuousAt
    (hw.mem_nhds ht.2)
  refine tendsto_nhds_unique_of_eventuallyEq ((h₁.smul h₂).continuousWithinAt (s := U))
    h₃.continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hw.mem_nhds ht.2)]
    with y hy hyw
  exact (congrArg (d y • ·) (he hy)).trans (h y ⟨hy, hyw⟩)

end Langlands.Analysis.Meromorphic

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.Continuation

open Langlands.RealReductive Langlands.Analysis.Meromorphic

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  [MeasurableSpace w.domain] {μ : Measure w.domain} (a : w.Continuation σ μ)
  {H : P.splitPart} {s ν : P.ComplexDual}

/-- The union of all fibers meeting the original regular domain. -/
def wallDomain (H : P.splitPart) : Set P.ComplexDual :=
  {ν | ∃ s ∈ a.domain, s H = ν H}

theorem domain_subset_wallDomain (H : P.splitPart) : a.domain ⊆ a.wallDomain H :=
  fun s hs => ⟨s, hs, rfl⟩

private theorem translated_chart (hν : ν ∈ a.wallDomain H) :
    ∃ p : P.ComplexDual → P.ComplexDual, Differentiable ℂ p ∧
      p ν ∈ a.domain ∧ ∀ s, p s H = s H := by
  obtain ⟨r, hr, he⟩ := hν
  refine ⟨fun s => s - ν + r,
    (differentiable_id.sub (differentiable_const _)).add (differentiable_const _),
    by simpa using hr, fun s => ?_⟩
  change P.wallEval H (s - ν + r) = P.wallEval H s
  rw [map_add, map_sub, show P.wallEval H r = P.wallEval H ν from he, sub_add_cancel]

theorem isOpen_wallDomain (H : P.splitPart) : IsOpen (a.wallDomain H) := by
  apply isOpen_iff_mem_nhds.mpr
  intro ν hν
  obtain ⟨p, hp, h, he⟩ := a.translated_chart hν
  exact mem_of_superset ((a.isOpen_domain.preimage hp.continuous).mem_nhds h)
    (fun s hs => ⟨p s, hs, he s⟩)

variable (hσ : σ.IsUnitary) (hw : w.HeightAlong H)

/-- Choose a regular representative in the fiber and transport it to `ν`.
Assign zero where the entire fiber misses the original domain. -/
def saturatedValue (ν : P.ComplexDual) : w.Operator σ ν := by
  classical
  exact if h : ∃ s ∈ a.domain, s H = ν H then
    a.onFiber hσ hw h.choose_spec.2 h.choose_spec.1 else 0

theorem inPicture_saturatedValue (hs : s ∈ a.domain) (he : s H = ν H)
    (x : P.ComplexDual) (y : Q.ComplexDual) :
    inPicture x y (a.saturatedValue hσ hw ν) = inPicture x y (a.value s) := by
  have h : ∃ r ∈ a.domain, r H = ν H := ⟨s, hs, he⟩
  rw [saturatedValue, dite_eq_left h, inPicture_onFiber]
  exact a.inPicture_eq_of_wall a hw (h.choose_spec.2.trans he.symm) h.choose_spec.1 hs x y

theorem saturatedValue_eq (hν : ν ∈ a.domain) :
    a.saturatedValue hσ hw ν = a.value ν := by
  have h : ∃ r ∈ a.domain, r H = ν H := ⟨ν, hν, rfl⟩
  rw [saturatedValue, dite_eq_left h]
  exact a.onFiber_eq hσ hw _ _ hν

theorem continuous_saturatedValue (ν : P.ComplexDual) :
    w.SmoothContinuous (a.saturatedValue hσ hw ν) := by
  rw [saturatedValue]
  split
  · exact a.continuous_onFiber hσ hw _ _
  · exact @continuous_const _ _
      (P.smoothInductionTopology σ ν) (Q.smoothInductionTopology (w.act σ) (w.parameter ν)) 0

theorem realizes_saturatedValue (hν : ν ∈ interior {s | Integrable (w.weight s) μ}) :
    w.Realizes μ (a.saturatedValue hσ hw ν) := by
  have hi : ν ∈ w.shiftedRegion μ 0 := by rwa [shiftedRegion_zero]
  rw [a.saturatedValue_eq hσ hw (a.initial_subset hi)]
  exact a.realizes_value hν

/-- Compare the family with a transverse curve on entire fibers above
a punctured neighborhood of any coordinate. -/
theorem saturatedValue_along {E : Type*} {p : ℂ → P.ComplexDual} (hp : a.AdmissibleMap p)
    (π : E → ℂ) (r : E → P.ComplexDual) (he : ∀ t, p (π t) H = r t H) (z : ℂ) :
    Wall.Along π (𝓝[≠] z) (fun t => a.saturatedValue hσ hw (r t))
      (fun u => a.value (p u)) := by
  filter_upwards [hp.eventually_mem z] with u hu
  rintro t rfl x y
  exact a.inPicture_saturatedValue hσ hw hu (he t) x y

private theorem meromorphic_test {f g : P.ComplexDual → ℂ}
    (hf : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) f a.domain)
    (he : ∀ s ∈ a.domain, ∀ ν, s H = ν H → g ν = f s) :
    IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) g (a.wallDomain H) := by
  refine hf.enlarge_scalar (a.domain_subset_wallDomain H) (a.isOpen_wallDomain H) ?_
    (fun s hs => he s hs s rfl)
  intro ν hν
  obtain ⟨p, hp, h, he'⟩ := a.translated_chart hν
  have hd := (isHolomorphicOn_iff_differentiableOn_scalar.mp hf.2.2.1).differentiableAt
    (a.isOpen_domain.mem_nhds h)
  apply DifferentiableAt.differentiableWithinAt
  refine (hd.comp ν (hp ν)).congr_of_eventuallyEq ?_
  filter_upwards [(a.isOpen_domain.preimage hp.continuous).mem_nhds h] with s hs
  exact he (p s) hs s (he' s)

theorem meromorphic_saturatedValue {x : P.ComplexDual}
    (F : P.normalizedInductionSmooth σ x) (y : Q.ComplexDual)
    (L : Q.normalizedInductionSpace (w.act σ) y →L[ℂ] ℂ) :
    IsMeromorphicOn 𝓘(ℂ, P.ComplexDual)
      (pictureCoefficient x y (a.saturatedValue hσ hw) F L) (a.wallDomain H) := by
  refine a.meromorphic_test (a.meromorphic F y L) (fun s hs ν he => ?_)
  simp only [pictureCoefficient, a.inPicture_saturatedValue hσ hw hs he]

theorem meromorphic_smooth_saturatedValue {x : P.ComplexDual} {y : Q.ComplexDual}
    (F : P.normalizedInductionSmooth σ x) (L : Q.normalizedInductionSmooth (w.act σ) y →ₗ[ℂ] ℂ)
    (hL : Continuous[Q.smoothInductionTopology (w.act σ) y, inferInstance] L) :
    IsMeromorphicOn 𝓘(ℂ, P.ComplexDual)
      (smoothPictureCoefficient x y (a.saturatedValue hσ hw) F L) (a.wallDomain H) := by
  refine a.meromorphic_test (a.meromorphic_smooth hσ F hL) (fun s hs ν he => ?_)
  simp only [smoothPictureCoefficient, a.inPicture_saturatedValue hσ hw hs he]

/-- The meromorphic family with saturated regular domain. -/
def saturatedFamily (x : P.ComplexDual) : w.MeromorphicFamily σ x where
  regular := a.wallDomain H
  op := a.saturatedValue hσ hw
  mero := fun F _ L => a.meromorphic_saturatedValue hσ hw F _ L

theorem saturatedFamily_fromIntegral (x : P.ComplexDual) :
    (a.saturatedFamily hσ hw x).FromIntegral μ :=
  fun _ _ hi => a.realizes_saturatedValue hσ hw hi

theorem regularAt_saturatedFamily (x : P.ComplexDual) (hν : ν ∈ a.wallDomain H) :
    (a.saturatedFamily hσ hw x).RegularAt ν :=
  MeromorphicFamily.regularAt_of_mem hν (a.continuous_saturatedValue hσ hw ν)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.Continuation
