import Langlands.Endoscopy.GlobalPacket.Exhaustion.SymmetricAlgebra
import Langlands.Global.AdelicTestConvolution
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.TraceFormula.CanonicalTwistedIsotypicTrace
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators
import Langlands.Representation.Unitary.IntegratedConvolutionProof

/-! # Closure and common operator formulas for locally symmetric tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ComplexConjugate ContDiff Manifold
open Langlands.Analysis Langlands.Hecke
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

universe v w r

private theorem span_conj {A K : Type*} (f : K → A → ℂ)
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k x => conj (f k x))) := by
  let B := Submodule.span ℂ (Set.range f)
  let T := (starLinearEquiv ℂ (A := A → ℂ)).toLinearMap
  apply Submodule.finiteDimensional_of_le (S₂ := B.map T)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact ⟨f k, Submodule.subset_span (Set.mem_range_self k), rfl⟩

private theorem fixed_convolution {A : Type*} [Group A] [MeasurableSpace A] (m : Measure A)
    (e : A → A) (he : MeasurePreserving e m m) (hi : Function.Involutive e)
    (hm : ∀ x y, e (x * y) = e x * e y) {f g : A → ℂ} (hf : f ∘ e = f) (hg : g ∘ e = g) :
    convolutionIntegral m f g ∘ e = convolutionIntegral m f g := by
  let E : A ≃ᵐ A := ⟨hi.toPerm e, he.measurable, he.measurable⟩
  have hf' (x) : f (e x) = f x := congrFun hf x
  have hg' (x) : g (e x) = g x := congrFun hg x
  funext x
  change (∫ a, f a * g (a⁻¹ * e x) ∂m) = _
  rw [← he.integral_comp E.measurableEmbedding (fun a => f a * g (a⁻¹ * e x))]
  have h (a) : (e a)⁻¹ * e x = e (a⁻¹ * x) := by
    apply mul_left_cancel (a := e a)
    rw [mul_inv_cancel_left, ← hm, mul_inv_cancel_left]
  simp only [hf', h, hg', convolutionIntegral]

private theorem fixed_star {A : Type*} [Group A] (e : A → A)
    (hm : ∀ x y, e (x * y) = e x * e y) {f : A → ℂ} (hf : f ∘ e = f) :
    (fun x => conj (f x⁻¹)) ∘ e = (fun x => conj (f x⁻¹)) := by
  have ho : e 1 = 1 := by
    apply mul_left_cancel (a := e 1)
    rw [← hm, mul_one, mul_one]
  funext x
  have h : (e x)⁻¹ = e x⁻¹ := by
    apply mul_left_cancel (a := e x)
    rw [mul_inv_cancel, ← hm, mul_inv_cancel, ho]
  simp only [Function.comp_apply, h, show f (e x⁻¹) = f x⁻¹ from congrFun hf x⁻¹]

section Compression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (W : Submodule ℂ H) [CompleteSpace W]

omit [CompleteSpace H] in
private theorem compress_mul (a b : H →L[ℂ] H) (hb : ∀ x ∈ W, b x ∈ W) :
    summandCompression W (a * b) = summandCompression W a * summandCompression W b := by
  ext1 x
  change W.orthogonalProjectionOnto (a (b x.val)) =
    W.orthogonalProjectionOnto (a (W.starProjection (b x.val)))
  rw [W.starProjection_eq_self_iff.mpr (hb _ x.property)]

private theorem compress_star (a : H →L[ℂ] H) :
    summandCompression W (star a) = star (summandCompression W a) := by
  change summandCompression W a.adjoint = (summandCompression W a).adjoint
  simp only [summandCompression, ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto]
  rfl

end Compression

open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure A)

private theorem test_conj {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
    {f : A → ℂ} (hf : IsAdelicTestFunction F G f) :
    IsAdelicTestFunction F G (fun x => conj (f x)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  obtain ⟨L, hl, hr⟩ := hf.1.2.2
  obtain ⟨U, hu, ht⟩ := hf.2.2
  refine ⟨⟨Complex.continuous_conj.comp hf.1.1, ?_, L, hl, fun l h x => congrArg conj (hr l h x)⟩,
    hf.2.1.comp_left (map_zero _), U, hu, fun l h x => congrArg conj (ht l h x)⟩
  intro b
  apply (isPlotSmooth_iff_contMDiff F G hs _).2
  exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff (n := ∞)).contMDiff.comp
    ((isPlotSmooth_iff_contMDiff F G hs _).1 (hf.1.2.1 b))

variable [LocallyOfFiniteType G.X.hom]

private theorem test_algebra (tests : AdelicHeckeTestStatement)
    {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom) (D : HeckeData F G)
    (hx : D.X = ⊥) (ht : D.θ = .refl _) :
    (∀ f ∈ D.space, ∀ g ∈ D.space, convolutionIntegral dg f g ∈ D.space) ∧
    (∀ f ∈ D.space, (fun x => conj (f x⁻¹)) ∈ D.space) := by
  let B : AdelicTwist F G := ⟨d, hs, 1, 1, continuous_const, fun _ _ => rfl, D.K, D.compact⟩
  have he (f) := ((tests B D (by rw [ht]; exact fun _ => rfl) rfl f).2 hx).1
  constructor
  · intro f hf g hg
    obtain ⟨a, rfl⟩ := (he f).mp hf
    obtain ⟨b, rfl⟩ := (he g).mp hg
    exact (he _).mpr ⟨⟨_, isAdelicTestFunction_convolutionIntegral hs a.property.1 b.property.1,
      isInfiniteSubgroupFiniteFunction_convolutionIntegral B.K a.property.1.1.1 b.property.1.1.1
        b.property.1.2.1 b.property.2.1,
      isInfiniteSubgroupFiniteFunction_convolutionIntegral_inv B.K a.property.1.1.1
        a.property.1.2.1 b.property.1.1.1 a.property.2.2⟩, rfl⟩
  · intro f hf
    obtain ⟨a, rfl⟩ := (he f).mp hf
    refine (he _).mpr ⟨⟨_, test_conj hs (isAdelicTestFunction_comp_inv hs a.property.1), ?_, ?_⟩, rfl⟩
    · exact span_conj (fun k : B.K => fun x : A => a.val (x * ofInfinite F G k.val)⁻¹) a.property.2.2
    · simp only [inv_inv]
      exact span_conj (fun k : B.K => fun x : A => a.val (x * ofInfinite F G k.val)) a.property.2.1

theorem symmetricAlgebra : SymmetricAlgebraStatement.{v,w,r} := by
  intro levels kernels symm tests F _ _ X _ _ D Q q t c σ cover H I π hn R M
  have hs := (D.level X.V le_rfl).twist.smooth
  obtain ⟨ha, he, -⟩ := symm levels kernels hs X.D D.central D.ordinary σ X.U.K X.levels cover H
  obtain ⟨mul, inv⟩ := test_algebra tests hs X.D D.central D.ordinary
  let vol : Measure (AdelicGroupPoints F X.G) := Measure.haar
  let : vol.IsMulRightInvariant := adelicHaarUnimodularity.2 F X.G D.reductive
  let : vol.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant vol
  let P := X.D.symmetric σ
  have hi (f : P) : Integrable f.val vol := D.test ⟨f.val, f.property.1⟩
  have hc (i : I) (x : (π i).V) : Continuous fun g => (π i).π g x :=
    (π i).continuous.comp (continuous_id.prodMk continuous_const)
  have hm (i : I) (x : (π i).V) : AEStronglyMeasurable (fun g => (π i).π g x) vol :=
    (hc i x).aestronglyMeasurable
  have hπ (i : I) (f : P) : (π i).act f =
      integratedIsometricAction vol (π i).π (hn i) (hm i) f.val (hi f) :=
    ContinuousLinearMap.ext fun x => (π i).integrated f x
  let ρ := canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive
  let n := norm_canonicalL2RightAction D.reductive
  let a := boundedAction ρ n
  let orbit := CanonicalSelectedTrace.orbit D.reductive
  have hR (f : P) : R f = integratedIsometricAction vol a n orbit f.val (hi f) :=
    (CanonicalSelectedTrace.action_eq D.reductive f.val (hi f)).symm
  let W := SelectedTrace.space (D.parts q t c)
  have hW (f : P) : ∀ x ∈ W, R f x ∈ W := by
    intro x hx
    exact canonicalIntegratedAction_mem_of_invariant F X.G D.reductive
      (Q := W) (Submodule.isClosed_topologicalClosure _)
      (SelectedTrace.invariant (D.parts q t c)) f.val (hi f) hx
  constructor
  · intro f g
    have hf := (he _).mp f.property
    have hg := (he _).mp g.property
    let h : P := ⟨convolutionIntegral vol f.val g.val, (he _).mpr
      ⟨mul _ hf.1 _ hg.1, fun v => fixed_convolution vol _ (ha v).1 (ha v).2.1 (ha v).2.2
        (hf.2 v) (hg.2 v)⟩⟩
    have hmul : R h = R f * R g := by
      rw [hR, hR, hR]
      exact (integratedActionConvolution _ _ vol a n orbit _ _ (hi f) (hi g)).choose_spec
    refine ⟨h, rfl, hmul, ?_, ?_⟩
    · change summandCompression W (R h) = summandCompression W (R f) * summandCompression W (R g)
      rw [hmul, compress_mul W _ _ (hW g)]
    · intro i
      rw [hπ, hπ, hπ]
      exact (integratedActionConvolution _ _ vol (π i).π (hn i) (hm i) _ _ (hi f) (hi g)).choose_spec
  · intro f
    have hf := (he _).mp f.property
    let h : P := ⟨(fun x => conj (f.val x⁻¹)), (he _).mpr
      ⟨inv _ hf.1, fun v => fixed_star _ (ha v).2.2 (hf.2 v)⟩⟩
    have hadj : R h = star (R f) := by
      rw [hR, hR]
      exact integratedIsometricAction_conjInv vol a n orbit _ (hi f) (hi h)
    refine ⟨h, rfl, hadj, ?_, ?_⟩
    · change summandCompression W (R h) = star (summandCompression W (R f))
      rw [hadj, compress_star]
    · intro i
      rw [hπ, hπ]
      exact integratedIsometricAction_conjInv vol (π i).π (hn i) (hm i) _ (hi f) (hi h)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
