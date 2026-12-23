import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFamily
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCarrying

/-! # Regularity and normalization along products of Weyl integrals -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Analysis.Meromorphic
open _root_.MeasureTheory Set
open scoped Manifold _root_.Topology

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {x ν : P.ComplexDual}

namespace WeylLift

variable {w : WeylLift P Q}

namespace MeromorphicFamily

/-- The regular domain contains all imaginary twists, and the operators
at all points of that domain are continuous on smooth sections. -/
structure RegularOnImaginary (A : w.MeromorphicFamily σ x) : Prop where
  mem : ∀ t : P.ComplexDual, (∀ X, (t X).re = 0) → t ∈ A.regular
  continuous : ∀ t ∈ A.regular, w.SmoothContinuous (A.op t)

variable {A B J K : w.MeromorphicFamily σ x}
  {c e : P.ComplexDual → ℂ} {U D : Set P.ComplexDual}
  {hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U}
  {he : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) e D}

theorem RegularOnImaginary.at_mem (hA : A.RegularOnImaginary) (ht : ν ∈ A.regular) :
    A.RegularAt ν :=
  regularAt_of_mem ht (hA.continuous ν ht)

theorem RegularOnImaginary.at_imaginary (hA : A.RegularOnImaginary) (hν : ∀ X, (ν X).re = 0) :
    A.RegularAt ν :=
  hA.at_mem (hA.mem ν hν)

/-- The scalar is the multiplier of the integral. Agreement is meromorphic,
so its value at a pole of either factor is irrelevant. -/
structure NormalizedBy (A J : w.MeromorphicFamily σ x)
    (hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U) : Prop where
  regular : A.RegularOnImaginary
  agrees : A.Agrees (J.scale hc)

theorem NormalizedBy.compare (hA : A.NormalizedBy J hc) (hB : B.NormalizedBy K he)
    (h : J.Agrees K) {W : Set P.ComplexDual} (ho : IsOpen W) (hne : W.Nonempty)
    (hf : EqOn c e W) : A.Agrees B := by
  refine hA.agrees.trans (Agrees.trans ?_ hB.agrees.symm)
  apply (J.scale hc).mero.eqOn_of_open (K.scale he).mero ho hne
  rintro t ⟨ht, ⟨-, hj⟩, -, hk⟩ F hF
  simp only [scale, inPicture_smul, hf ht]
  exact congrArg (e t • ·) (h t ⟨hj, hk⟩ F hF)

theorem NormalizedBy.unique [MeasurableSpace w.domain] {μ : Measure w.domain}
    [BorelSpace w.domain] [IsFiniteMeasureOnCompacts μ]
    (hA : A.NormalizedBy J hc) (hB : B.NormalizedBy K he)
    (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives)
    (hJ : J.FromIntegral μ) (hK : K.FromIntegral μ)
    {W : Set P.ComplexDual} (ho : IsOpen W) (hne : W.Nonempty) (hf : EqOn c e W)
    (ht : ν ∈ A.regular ∩ B.regular) : A.op ν = B.op ν :=
  (hA.compare hB (J.unique K hμ hw hJ hK) ho hne hf).specialize hσ
    (hA.regular.at_mem ht.1) (hB.regular.at_mem ht.2)

end MeromorphicFamily

theorem normalizedBy_leftFamily (w : WeylLift P Q) (σ : HilbertRepresentation.{v,d}
    P.zeroLeviSubgroup) (x : P.ComplexDual) (hσ : σ.IsUnitary) (hw : w.Carries)
    (hk : w.rep ∈ R.maximalCompact) :
    (w.leftFamily σ x hw hk).NormalizedBy (w.leftFamily σ x hw hk) (isMeromorphicOn_const 1) := by
  refine ⟨⟨fun _ _ => mem_univ _, fun t _ => (w.regularAt_leftFamily σ t x hσ hw hk).continuous⟩,
    fun t _ F _ => ?_⟩
  simp only [MeromorphicFamily.scale, one_smul]

theorem Continuation.normalizedBy_wall [MeasurableSpace w.domain] {μ : Measure w.domain}
    (a : w.Continuation σ μ) {H : P.splitPart} {c : ℂ → ℂ} (hH : H ≠ 0)
    (hc : ∀ z, MeromorphicAt c z) (hσ : σ.IsUnitary) (hw : w.HeightAlong H)
    {U : ∀ t, w.Operator σ t}
    (hu : Wall.Regularizes (P.wallEval H) (fun t => c (t H) • a.saturatedValue hσ hw t) U)
    (x : P.ComplexDual) :
    (a.normalizedFamily hH hc hσ hw hu x).NormalizedBy (a.family x)
      (P.wallEval_meromorphic hc hH) :=
  ⟨⟨fun _ ht => Or.inr (ht H), fun t _ => a.continuous_normalized hσ hw hu t⟩,
    a.normalizedFamily_agrees hH hc hσ hw hu x⟩

end WeylLift

namespace Product

variable {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S} (p : Product a b w)
  {A J : a.MeromorphicFamily σ x} {B K : b.MeromorphicFamily (a.act σ) (a.parameter x)}
  {L : w.MeromorphicFamily σ x}
  (had : Langlands.Archimedean.IsAdmissible (a.act σ).action Q.zeroLevi.maximalCompact)
  (hbd : Langlands.Archimedean.IsAdmissible (b.act (a.act σ)).action S.zeroLevi.maximalCompact)

theorem regularOnImaginary_join (hσ : σ.IsUnitary)
    (hA : A.RegularOnImaginary) (hB : B.RegularOnImaginary) :
    (p.joinFamily A B had hbd).RegularOnImaginary where
  mem t ht := ⟨hA.mem t ht, hB.mem (a.parameter t) (fun X => ht (a.split X))⟩
  continuous _ ht :=
    (p.regularAt_joinFamily had hbd hσ (hA.at_mem ht.1) (hB.at_mem ht.2)).continuous

/-- A length-additive step. The direct multiplier need only agree with the
product of the two multipliers on a nonempty open set. -/
theorem normalizedBy_join
    [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
    {μ : Measure a.domain} {η : Measure b.domain} {ξ : Measure w.domain}
    [BorelSpace a.domain] [BorelSpace b.domain] [BorelSpace w.domain]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts ξ]
    [SFinite μ] [SFinite η]
    (hσ : σ.IsUnitary) (hμ : a.MeasureLaw μ) (hη : b.MeasureLaw η) (hξ : w.MeasureLaw ξ)
    (ha : a.HasOppositeRepresentatives) (hb : b.HasOppositeRepresentatives)
    (hw : w.HasOppositeRepresentatives) (hn : a.NoCancellation b)
    (hp : MeasurePreserving p.chart (μ.prod η) ξ)
    (hJ : J.FromIntegral μ) (hK : K.FromIntegral η) (hL : L.FromIntegral ξ)
    {c e : P.ComplexDual → ℂ} {d : Q.ComplexDual → ℂ}
    {U W D : Set P.ComplexDual} {V : Set Q.ComplexDual}
    {hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U}
    {hd : IsMeromorphicOn 𝓘(ℂ, Q.ComplexDual) d V}
    (he : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) e D)
    (ho : IsOpen W) (hne : W.Nonempty) (hf : ∀ t ∈ W, e t = c t * d (a.parameter t))
    (hA : A.NormalizedBy J hc) (hB : B.NormalizedBy K hd) :
    (p.joinFamily A B had hbd).NormalizedBy L he := by
  have hj : L.Agrees (p.joinFamily J K had hbd) :=
    p.eq_join_continuations J K L had hbd hμ hη hξ ha hb hw hn hp hJ hK hL
  exact ⟨p.regularOnImaginary_join had hbd hσ hA.regular hB.regular,
    (p.agrees_scaled_join had hbd hc hd he ho hne hf hj hA.agrees hB.agrees
      (.refl (L.scale he))).symm⟩

end Product
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
