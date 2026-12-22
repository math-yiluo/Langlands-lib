import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallParameter
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReindex
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylContinuation

/-! # Constancy of the Weyl integral on fibers of a wall coordinate -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic
open _root_.MeasureTheory Set Filter
open scoped Manifold _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {H : P.splitPart} {ν ν' : P.ComplexDual}

/-- The entire height image lies on the line spanned by `H`. -/
def HeightAlong (w : WeylLift P Q) (H : P.splitPart) : Prop :=
  ∀ z, w.height z ∈ ℝ ∙ H

namespace HeightAlong

variable (hw : w.HeightAlong H)
include hw

theorem eval_eq (h : ν H = ν' H) (z : w.domain) : ν (w.height z) = ν' (w.height z) := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hw z)
  rw [← hr, map_smul, map_smul, h]

theorem weight_eq (h : ν H = ν' H) : w.weight ν = w.weight ν' := by
  funext z
  rw [weight, weight, hw.eval_eq h]

variable [MeasurableSpace w.domain] {μ : Measure w.domain}

theorem mem_initial (h : ν H = ν' H) (hν : ν ∈ w.shiftedRegion μ 0) :
    ν' ∈ w.shiftedRegion μ 0 := by
  rw [shiftedRegion_zero] at hν ⊢
  let f := fun s : P.ComplexDual => s - ν' + ν
  have hf : Continuous f := (continuous_id.sub continuous_const).add continuous_const
  have hν' : f ν' ∈ interior {s | Integrable (w.weight s) μ} := by simpa [f] using hν
  refine interior_maximal (t := f ⁻¹' interior {s | Integrable (w.weight s) μ})
    (fun s hs => ?_) (isOpen_interior.preimage hf) hν'
  have he : s H = f s H := by
    change P.wallEval H s = P.wallEval H (s - ν' + ν)
    rw [map_add, map_sub, show P.wallEval H ν = P.wallEval H ν' from h, sub_add_cancel]
  change Integrable (w.weight s) μ
  rw [hw.weight_eq he]
  exact interior_subset (s := {s | Integrable (w.weight s) μ}) hs

theorem inPicture_eq (h : ν H = ν' H) {J : w.Operator σ ν} {J' : w.Operator σ ν'}
    (hJ : w.Realizes μ J) (hJ' : w.Realizes μ J') (x : P.ComplexDual) (y : Q.ComplexDual) :
    inPicture x y J = inPicture x y J' := by
  apply LinearMap.ext
  intro F
  apply ext_compact (w.act σ) y
  intro k
  rw [inPicture_apply, inPicture_apply, flatTransport_compact, flatTransport_compact,
    ← (hJ _ _).2, ← (hJ' _ _).2]
  apply integral_congr_ae
  filter_upwards with z
  have he := hw.eval_eq h z
  induction z using Quotient.inductionOn with
  | h n =>
    rw [height_mk] at he
    have sub (s : P.ComplexDual) (X : P.splitPart) : (x - s) X = x X - s X := rfl
    rw [kernel_mk, kernel_mk, flatTransport_apply, flatTransport_apply,
      mul_assoc, P.iwasawaHeight_compact_mul, sub, sub, he]

end HeightAlong

namespace Continuation

variable [MeasurableSpace w.domain] {μ : Measure w.domain} (a b : w.Continuation σ μ)

/-- Use the common domain of the exhaustion for the compact-picture family. -/
def family (x : P.ComplexDual) : w.MeromorphicFamily σ x where
  regular := a.domain
  op := a.value
  mero := fun F _ L => a.meromorphic F _ L

theorem family_fromIntegral (x : P.ComplexDual) : (a.family x).FromIntegral μ :=
  fun _ _ h => a.realizes_value h

/-- Translating parameters along a wall fiber preserves the initial region.
This allows comparison even for two distinct systems of shifted numerators. -/
theorem inPicture_eq_of_wall (hw : w.HeightAlong H) (h : ν H = ν' H)
    (hν : ν ∈ a.domain) (hν' : ν' ∈ b.domain) (x : P.ComplexDual) (y : Q.ComplexDual) :
    inPicture x y (a.value ν) = inPicture x y (b.value ν') := by
  let p := fun s : P.ComplexDual => s - ν + ν'
  have hp : b.AdmissibleMap p := by
    refine ⟨(differentiable_id.sub (differentiable_const _)).add (differentiable_const _), ?_⟩
    intro n he
    apply b.nonzero n
    funext s
    simpa [p] using congrFun he (s - ν' + ν)
  have he (s : P.ComplexDual) : s H = p s H := by
    change P.wallEval H s = P.wallEval H (s - ν + ν')
    rw [map_add, map_sub, show P.wallEval H ν = P.wallEval H ν' from h, sub_add_cancel]
  have hpν : p ν = ν' := by simp [p]
  apply LinearMap.ext
  intro F
  apply embed_injective (w.act σ) y
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have hm := (a.regular F y L).meromorphic.eqOn_of_eqOn_open
    ((b.regular F y L).meromorphic_comp hp) (a.isOpen 0) (a.isConnected 0).nonempty
  have hh : ν ∈ a.domain ∩ p ⁻¹' b.domain := ⟨hν, by simpa [hpν] using hν'⟩
  have ht := hm (by
    intro s hs
    have hs' := hw.mem_initial (he s) hs.1
    have h₁ := a.realizes_value (ν := s) (by rw [← shiftedRegion_zero]; exact hs.1)
    have h₂ := b.realizes_value (ν := p s) (by rw [← shiftedRegion_zero]; exact hs')
    exact congrArg (fun A : P.normalizedInductionSmooth σ x →ₗ[ℂ]
      Q.normalizedInductionSmooth (w.act σ) y =>
        L (Q.normalizedInductionEmbed (w.act σ) y (A F))) (hw.inPicture_eq (he s) h₁ h₂ x y))
    hh
  dsimp only at ht
  rw [hpν] at ht
  exact ht

end Continuation
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
