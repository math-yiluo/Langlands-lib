import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularProduct
import Langlands.Analysis.Meromorphic.ImaginaryHyperplaneDivision

/-! # Uniqueness of meromorphic intertwiners from imaginary twists -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic
open Set Metric
open scoped Manifold _root_.Topology

universe u v b c

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R}

namespace Langlands.RealReductive.ParabolicPair.ComplexDual

theorem imaginary_of_coordinates {t : S.ComplexDual}
    (h : ∀ i, (coordinates S t i).re = 0) (X : S.splitPart) : (t X).re = 0 := by
  let f := Complex.reLm.comp (show S.splitPart →ₗ[ℝ] ℂ from t)
  have hf : f = 0 := (Module.finBasis ℝ S.splitPart).ext (fun i => h i)
  exact DFunLike.congr_fun hf X

/-- A common regular neighborhood of zero suffices for the totally real
identity principle on the split dual. -/
theorem eqOn_of_imaginary {U V : Set S.ComplexDual} {f g : S.ComplexDual → ℂ}
    (hf : IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) f U)
    (hg : IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) g V) (h₀ : 0 ∈ U ∩ V)
    (he : ∀ t ∈ U ∩ V, (∀ X, (t X).re = 0) → f t = g t) : EqOn f g (U ∩ V) := by
  let : FiniteDimensional ℂ S.ComplexDual := (coordinates S).symm.finiteDimensional
  let e := (coordinates S).toContinuousLinearEquiv
  have ha := hf.pullback_equiv e.symm
  have hb := hg.pullback_equiv e.symm
  have hz : 0 ∈ e.symm ⁻¹' U ∩ e.symm ⁻¹' V := by
    simpa only [mem_inter_iff, mem_preimage, map_zero] using h₀
  obtain ⟨δ, hδ, hi⟩ := Metric.isOpen_iff.mp (ha.1.inter hb.1) 0 hz
  have hd := ((isHolomorphicOn_iff_differentiableOn_scalar.mp ha.2.2.1).mono
    (hi.trans inter_subset_left)).sub
    ((isHolomorphicOn_iff_differentiableOn_scalar.mp hb.2.2.1).mono (hi.trans inter_subset_right))
  have heq : EqOn (f ∘ e.symm) (g ∘ e.symm)
      (ball 0 δ ∩ (e.symm ⁻¹' U ∩ e.symm ⁻¹' V)) := by
    intro s hs
    apply sub_eq_zero.mp
    refine ImaginaryHyperplane.eqOn_zero_of_eqOn_imaginary (fun _ => rfl) hd ?_ s hs.1
    intro z hz' hzre
    refine sub_eq_zero.mpr (he (e.symm z) (hi hz') (imaginary_of_coordinates ?_))
    change ∀ i, (e (e.symm z) i).re = 0
    rw [e.apply_symm_apply]
    exact hzre
  intro t ht
  have ht' : e t ∈ e.symm ⁻¹' U ∩ e.symm ⁻¹' V := by
    simpa only [mem_inter_iff, mem_preimage, e.symm_apply_apply] using ht
  simpa only [Function.comp_apply, e.symm_apply_apply] using
    ha.eqOn_of_eqOn_open hb isOpen_ball ⟨_, mem_ball_self hδ⟩ heq ht'

end Langlands.RealReductive.ParabolicPair.ComplexDual

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Tested

open Langlands.Archimedean

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,c} Q.zeroLeviSubgroup}
  {x : P.ComplexDual} {y : Q.ComplexDual} {U V : Set S.ComplexDual}
  {p : S.ComplexDual → P.ComplexDual} {q : S.ComplexDual → Q.ComplexDual}
  {A B : ∀ t, (Ind P σ (p t)).IntertwiningMap (Ind Q τ (q t))}

theorem eqOn_of_imaginary
    (hA : Tested x y A (fun f => IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) f U))
    (hB : Tested x y B (fun f => IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) f V))
    (h₀ : 0 ∈ U ∩ V)
    (he : ∀ t ∈ U ∩ V, (∀ X, (t X).re = 0) →
      ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
        inPicture x y (A t) F = inPicture x y (B t) F) :
    ∀ t ∈ U ∩ V, ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x y (A t) F = inPicture x y (B t) F := by
  intro t ht F hF
  apply embed_injective τ y
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  refine ParabolicPair.ComplexDual.eqOn_of_imaginary (hA F hF L) (hB F hF L) h₀ ?_ ht
  intro s hs hi
  simp only [pictureCoefficient, he s hs hi F hF]

/-- Equality of operator families at the purely imaginary twists in a given set. -/
def AgreeOnImaginary (A B : ∀ t, (Ind P σ (p t)).IntertwiningMap (Ind Q τ (q t)))
    (W : Set S.ComplexDual) : Prop :=
  ∀ t ∈ W, (∀ X, (t X).re = 0) → A t = B t

/-- Pass from the imaginary product law to equality on smooth sections
throughout the common regular domain. -/
theorem eq_of_imaginary
    (hA : Tested x y A (fun f => IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) f U))
    (hB : Tested x y B (fun f => IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) f V))
    (h₀ : 0 ∈ U ∩ V) (he : AgreeOnImaginary A B (U ∩ V))
    (hσ : σ.IsUnitary) {t : S.ComplexDual} (ht : t ∈ U ∩ V)
    (ha : Continuous[P.smoothInductionTopology σ (p t),
      Q.smoothInductionTopology τ (q t)] (A t))
    (hb : Continuous[P.smoothInductionTopology σ (p t),
      Q.smoothInductionTopology τ (q t)] (B t)) : A t = B t := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (p t)) :=
    P.smoothInductionTopology σ (p t)
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth τ (q t)) :=
    Q.smoothInductionTopology τ (q t)
  have hj := Q.continuous_normalizedInductionEmbed τ (q t)
  exact eq_of_dense_tests (hA.eqOn_of_imaginary hB h₀
    (fun s hs hi F _ => by rw [he s hs hi]) t ht)
    (P.dense_smoothInduction_kFinite σ (p t) hσ) (hj.comp ha) (hj.comp hb)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Tested
