import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayMultiplicity
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSmoothSystem

/-! # Character independence of the normalized root operators -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive MeasureTheory Set
open Langlands.Analysis.Meromorphic
open scoped NNReal Manifold

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel ArchimedeanFactors

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R}

variable {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}

namespace WeylLift.MeromorphicFamily

variable {w : WeylLift P Q} {π : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  [MeasurableSpace w.domain] {μ : Measure w.domain} {x : P.ComplexDual}

/-- Increasing the measure by a positive factor and decreasing the multiplier
by the same factor leaves the normalized meromorphic family unchanged. -/
theorem NormalizedBy.rescale {A : w.MeromorphicFamily π x} {J : w.Continuation π μ}
    {c e : P.ComplexDual → ℂ} {U V : Set P.ComplexDual}
    {hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U}
    (h : A.NormalizedBy (J.family x) hc) {r : ℝ} (hr : 0 < r)
    (he : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) e V) (hce : ∀ t, (r : ℂ) * e t = c t) :
    A.NormalizedBy ((J.rescale hr).family x) he := by
  refine ⟨h.regular, h.agrees.trans ?_⟩
  intro t _ F _
  simp only [scale, Continuation.family, Continuation.rescale_value, smul_smul,
    mul_comm (e t) (r : ℂ), hce]

end WeylLift.MeromorphicFamily

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

namespace RootSpectrum

variable (D : RootSpectrum S) (B : RootBases S) {r s : ℝ≥0} (hr : r ≠ 0) (hs : s ≠ 0)
  (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hv : D.RayVolumes r)

include hv in
theorem normalizes_of_standard (i j : CompactLabel S) {A : RatioFamily σ i j}
    (ha : (B.integral hs hi hu D.standard.multiplier i j).Normalizes A) :
    (B.integral (mul_ne_zero hr hs) hi hu D.multiplier i j).Normalizes A := by
  let w := i.lift.ratio j.lift
  let J := B.continuation hs hi hu i j
  let n := Module.finrank ℝ w.reverseSpace
  have hp : 0 < (r : ℝ) ^ n := pow_pos (NNReal.coe_pos.mpr (pos_of_ne_zero hr)) _
  have he (t : i.pair.ComplexDual) : (((r : ℝ) ^ n : ℝ) : ℂ) * D.multiplier.scalar i j t =
      D.standard.multiplier.scalar i j t := by
    rw [Complex.ofReal_pow]
    exact D.scalar_standard hv i j t
  change A.NormalizedBy (J.family (i.lift.parameter 0)) (D.standard.multiplier.mero i j) at ha
  refine RatioIntegral.normalizes_of_integral
    (ha.rescale hp (D.multiplier.mero i j) he) ?_ ⟨univ, isOpen_univ, univ_nonempty, fun _ _ => rfl⟩
  change ((J.rescale hp).family (i.lift.parameter 0)).FromIntegral (B.rootVolume (r*s) j.lift w)
  rw [B.rootVolume_mul]
  exact (J.rescale hp).family_fromIntegral _

/-- Use exactly the standard families and their domains in the new normalization. -/
def transfer (hv : D.RayVolumes r) (A : Normalization (B.integral hs hi hu D.standard.multiplier)) :
    Normalization (B.integral (mul_ne_zero hr hs) hi hu D.multiplier) where
  family := A.family
  normalizes i j := D.normalizes_of_standard B hr hs hi hu hv i j (A.normalizes i j)

theorem transfer_smooth (A : Normalization (B.integral hs hi hu D.standard.multiplier))
    (h : A.Smooth) : (D.transfer B hr hs hi hu hv A).Smooth := h

/-- Any two regular choices agree at each common regular point. -/
theorem eq_standard (A : Normalization (B.integral (mul_ne_zero hr hs) hi hu D.multiplier))
    (C : Normalization (B.integral hs hi hu D.standard.multiplier)) (i j : CompactLabel S)
    {t : i.pair.ComplexDual} (ha : t ∈ (A.family i j).regular) (hc : t ∈ (C.family i j).regular)
    (hvol : D.RayVolumes r) : (A.family i j).op t = (C.family i j).op t := by
  have hA := A.normalizes i j
  have hC := D.normalizes_of_standard B hr hs hi hu hvol i j (C.normalizes i j)
  unfold RatioIntegral.Normalizes at hA hC
  exact (hA.agrees.trans hC.agrees.symm).specialize (i.lift.act_unitary hu)
    (hA.regular.at_mem ha) (hC.regular.at_mem hc)

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
