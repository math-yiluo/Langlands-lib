import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSmoothMultiplier

/-! # Products for the individual normalized smooth lifts -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive MeasureTheory Set
open Langlands.Analysis.Meromorphic
open scoped NNReal Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {a : WeylLift S P} {b : WeylLift P Q} {w : WeylLift S Q}

namespace MeromorphicFamily

variable {x : S.ComplexDual}

/-- The two sides agree as coefficient-valued functions on every smooth
input at common regular parameters. The intermediate data are literal. -/
def Composes (A : a.MeromorphicFamily σ x)
    (B : b.MeromorphicFamily (a.act σ) (a.parameter x)) (C : w.MeromorphicFamily σ x) : Prop :=
  ∀ t ∈ A.regular, a.parameter t ∈ B.regular → t ∈ C.regular →
    ∀ F : S.normalizedInductionSmooth σ t,
      (C.op t F).val = (B.op (a.parameter t) (A.op t F)).val

theorem Composes.imaginary {A : a.MeromorphicFamily σ x}
    {B : b.MeromorphicFamily (a.act σ) (a.parameter x)} {C : w.MeromorphicFamily σ x}
    (h : A.Composes B C) (hA : A.RegularOnImaginary) (hB : B.RegularOnImaginary)
    (hC : C.RegularOnImaginary) {t : S.ComplexDual} (ht : ∀ X, (t X).re = 0)
    (F : S.normalizedInductionSmooth σ t) :
    (C.op t F).val = (B.op (a.parameter t) (A.op t F)).val :=
  h t (hA.mem t ht) (hB.mem _ (fun X => ht (a.split X))) (hC.mem t ht) F

end MeromorphicFamily

namespace CompactLabel.Normalization

variable {D : ∀ i j, RatioIntegral σ i j} (A : Normalization D)
  (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
  (hw : w.rep ∈ R.maximalCompact)

/-- The second integral uses the representation already transported by `a`.
Its exact endpoint is the label for the composite representative. -/
def afterCompactLift (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact) :
    b.MeromorphicFamily (a.act σ) (a.parameter 0) :=
  A.onLift (atLift a ha) ((atLift a ha).follow b hb) (ratio_follow (atLift a ha) b hb)

theorem afterCompactLift_domain :
    a.parameter ⁻¹' (A.afterCompactLift ha hb).regular =
      A.system.domain (atLift a ha) ((atLift a ha).follow b hb) :=
  A.onLift_domain _ _ (ratio_follow (atLift a ha) b hb)

theorem afterCompactLift_apply (t : S.ComplexDual)
    (F : P.normalizedInductionSmooth (a.act σ) (a.parameter t)) :
    ((A.afterCompactLift ha hb).op (a.parameter t) F).val =
      (A.system.op (atLift a ha) ((atLift a ha).follow b hb) t F).val :=
  A.onLift_apply _ _ (ratio_follow (atLift a ha) b hb) t F

private local instance (v : WeylLift P Q) : MeasurableSpace v.domain := borel _

theorem Smooth.afterCompactLift {B : RootBases S} {r : ℝ≥0} {hr : r ≠ 0}
    {hi : σ.IsIrreducible} {hu : σ.IsUnitary} {c : RatioMultiplier S}
    {N : Normalization (B.integral hr hi hu c)} (h : N.Smooth) :
    (N.afterCompactLift ha hb).SmoothIntegral (B.rootVolume r (a.inverseLift.ratio b) b)
      (c.mero (atLift a ha) ((atLift a ha).follow b hb)) :=
  h.onLift _ _ (ratio_follow (atLift a ha) b hb)

variable (H : IntegralSystem D)
  {f : S.ComplexDual → ℂˣ} {g : P.ComplexDual → ℂˣ} {k : S.ComplexDual → ℂˣ}
  (hf : IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) (fun t => (f t : ℂ)) univ)
  (hg : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) (fun t => (g t : ℂ)) univ)
  (hk : IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) (fun t => (k t : ℂ)) univ)

include H

/-- The scalar correction for the right discrepancy gives the literal
product of the two individual operators on every smooth vector. -/
theorem composes (e : RightDefect σ (a.inverseLift.ratio b) w)
    (he : ∀ t, f t * g (a.parameter t) = k t * e.scalar) :
    ((A.atCompactLift a ha).multiply hf).Composes
      ((A.afterCompactLift ha hb).multiply hg) ((A.atCompactLift w hw).multiply hk) := by
  intro t ht ht' ht'' F
  have h₁ : t ∈ A.system.domain (baseLabel S) (atLift a ha) := by
    rw [← A.atCompactLift_domain a ha]
    exact ht
  have h₂ : t ∈ A.system.domain (atLift a ha) ((atLift a ha).follow b hb) := by
    rw [← A.afterCompactLift_domain ha hb]
    exact ht'
  have h₃ : t ∈ A.system.domain (baseLabel S) (atLift w hw) := by
    rw [← A.atCompactLift_domain w hw]
    exact ht''
  have hp := A.product_of_defect H e _ _ h₁ h₂ h₃ (f t) (g (a.parameter t)) (k t) (he t)
  funext z
  have heq := congrArg (fun T => (T F).val z) hp
  simp only [MeromorphicFamily.multiply, A.atCompactLift_op, Representation.IntertwiningMap.smul_apply]
  let U := (f t : ℂ) • A.system.op (baseLabel S) (atLift a ha) t F
  change _ = (g (a.parameter t) : ℂ) • ((A.afterCompactLift ha hb).op (a.parameter t) U).val z
  rw [A.afterCompactLift_apply]
  exact heq.trans (e.cast_apply (ha := ((atLift a ha).follow b hb).compact) (hb := hw) H t
    ((g (a.parameter t) : ℂ) • A.system.op (atLift a ha) ((atLift a ha).follow b hb) t U) z)

theorem unit_apply (t : S.ComplexDual)
    (ht : t ∈ (A.atCompactLift (unitLift S) (baseLabel S).compact).regular)
    (he : f t = 1) (F : S.normalizedInductionSmooth σ t) :
    (((A.atCompactLift (unitLift S) (baseLabel S).compact).multiply hf).op t F).val = F.val := by
  erw [A.atCompactLift_domain] at ht
  change (((f t : ℂ) • (A.atCompactLift (unitLift S) (baseLabel S).compact).op t) F).val = _
  erw [he, Units.val_one, A.atCompactLift_op, A.identity H (baseLabel S) ht]
  exact congrArg Subtype.val (one_smul ℂ F)

/-- The two off-diagonal domains suffice for the inverse law. -/
theorem inverse_apply {b' : WeylLift P S} (hb' : b'.rep ∈ R.maximalCompact)
    (e : RightDefect σ (a.inverseLift.ratio b') (unitLift S))
    {t : S.ComplexDual} (ht : t ∈ (A.atCompactLift a ha).regular)
    (ht' : a.parameter t ∈ (A.afterCompactLift ha hb').regular)
    (he : f t * g (a.parameter t) = e.scalar) (F : S.normalizedInductionSmooth σ t) :
    (((A.afterCompactLift ha hb').multiply hg).op (a.parameter t)
      (((A.atCompactLift a ha).multiply hf).op t F)).val = F.val := by
  rw [A.atCompactLift_domain] at ht
  have h₂ : t ∈ A.system.domain (atLift a ha) ((atLift a ha).follow b' hb') := by
    rw [← A.afterCompactLift_domain ha hb']
    exact ht'
  have hp := A.inverse_of_defect H e _ ht h₂ (f t) (g (a.parameter t)) he
  funext z
  have heq := congrArg (fun T => (T F).val z) hp
  let U := (f t : ℂ) • (A.atCompactLift a ha).op t F
  change (g (a.parameter t) : ℂ) • ((A.afterCompactLift ha hb').op (a.parameter t) U).val z = _
  rw [A.afterCompactLift_apply]
  dsimp only [U]
  rw [A.atCompactLift_op]
  exact (e.cast_apply (ha := ((atLift a ha).follow b' hb').compact) (hb := (baseLabel S).compact) H t
    ((g (a.parameter t) : ℂ) • A.system.op (atLift a ha) ((atLift a ha).follow b' hb') t
      ((f t : ℂ) • A.system.op (baseLabel S) (atLift a ha) t F)) z).symm.trans heq

end CompactLabel.Normalization
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
