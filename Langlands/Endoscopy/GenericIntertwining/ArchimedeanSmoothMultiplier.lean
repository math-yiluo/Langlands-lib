import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLiftIntegral
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChosenProduct

/-! # Entire scalar factors on normalized smooth integrals -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive MeasureTheory Set
open Langlands.Analysis.Meromorphic
open scoped NNReal Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R}

namespace WeylLift.MeromorphicFamily

variable {w : WeylLift P Q} {π : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {x : P.ComplexDual} {k : P.ComplexDual → ℂ}
  (hk : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) k univ)

/-- Multiply by a scalar holomorphic on the whole parameter space, using
exactly the original regular domain. -/
def multiply (A : w.MeromorphicFamily π x)
    (hk : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) k univ) : w.MeromorphicFamily π x where
  regular := A.regular
  op t := k t • A.op t
  mero := A.mero.smul fun _ hf => by simpa only [univ_inter] using hk.mul hf

variable {A J : w.MeromorphicFamily π x}
  {c : P.ComplexDual → ℂ} {U : Set P.ComplexDual}
  {hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U}

theorem SmoothHolomorphic.multiply (h : A.SmoothHolomorphic) :
    (A.multiply hk).SmoothHolomorphic := by
  intro F L hL
  have hd := (isHolomorphicOn_iff_differentiableOn_scalar.mp hk.2.2.1).mono
    (subset_univ A.regular)
  refine (hd.mul (h F L hL)).congr ?_
  intro t _
  simp only [smoothPictureCoefficient, MeromorphicFamily.multiply, inPicture_smul,
    map_smul, smul_eq_mul, Pi.mul_apply]

theorem NormalizedBy.multiply (h : A.NormalizedBy J hc) :
    (A.multiply hk).NormalizedBy J (hk.mul hc) := by
  refine ⟨⟨h.regular.mem, fun t ht => (h.regular.continuous t ht).smul (k t)⟩, ?_⟩
  rintro t ⟨ht, ⟨-, hc'⟩, hj⟩ F hF
  have he := h.agrees t ⟨ht, hc', hj⟩ F hF
  simp only [MeromorphicFamily.multiply, scale, inPicture_smul, Pi.mul_apply, mul_smul] at he ⊢
  rw [he]

theorem SmoothIntegral.multiply [MeasurableSpace w.domain] {μ : Measure w.domain}
    (h : A.SmoothIntegral μ hc) : (A.multiply hk).SmoothIntegral μ (hk.mul hc) := by
  obtain ⟨hs, J, hJ⟩ := h
  exact ⟨hs.multiply hk, J, hJ.multiply hk⟩

end WeylLift.MeromorphicFamily

namespace WeylLift.CompactLabel.Normalization

variable {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {D : ∀ i j, RatioIntegral σ i j} (A : Normalization D)
  (i j : CompactLabel S) {w : WeylLift i.pair j.pair} (hw : i.lift.ratio j.lift = w)
  {k : CompactLabel S → CompactLabel S → S.ComplexDual → ℂ}
  (hk : ∀ i j, IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) (k i j) univ)

/-- The extra factor is expressed in the common source coordinates. -/
def multipliedLift (hw : i.lift.ratio j.lift = w)
    (hk : ∀ i j, IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) (k i j) univ) :
    w.MeromorphicFamily (i.lift.act σ) (i.lift.parameter 0) :=
  (A.onLift i j hw).multiply ((hk i j).pullback_equiv i.lift.parameterEquiv.symm)

theorem multipliedLift_domain :
    i.lift.parameter ⁻¹' (A.multipliedLift i j hw hk).regular =
      (A.withMultiplier k hk).domain i j :=
  A.onLift_domain i j hw

theorem multipliedLift_apply (t : S.ComplexDual)
    (F : i.pair.normalizedInductionSmooth (i.lift.act σ) (i.lift.parameter t)) :
    ((A.multipliedLift i j hw hk).op (i.lift.parameter t) F).val =
      ((A.withMultiplier k hk).op i j t F).val := by
  change ((k i j (i.lift.parameterEquiv.symm (i.lift.parameterEquiv t)) •
    (A.onLift i j hw).op (i.lift.parameter t)) F).val = ((k i j t • A.system.op i j t) F).val
  rw [ContinuousLinearEquiv.symm_apply_apply, Representation.IntertwiningMap.smul_apply,
    Representation.IntertwiningMap.smul_apply]
  exact congrArg (k i j t • ·) (A.onLift_apply i j hw t F)

private local instance (v : WeylLift P Q) : MeasurableSpace v.domain := borel _

theorem Smooth.multipliedLift {B : RootBases S} {r : ℝ≥0} {hr : r ≠ 0}
    {hi : σ.IsIrreducible} {hu : σ.IsUnitary} {c : RatioMultiplier S}
    {N : Normalization (B.integral hr hi hu c)} (h : N.Smooth) :
    (N.multipliedLift i j hw hk).SmoothIntegral (B.rootVolume r j.lift w)
      (((hk i j).pullback_equiv i.lift.parameterEquiv.symm).mul (c.mero i j)) :=
  (h.onLift i j hw).multiply _

end WeylLift.CompactLabel.Normalization
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
