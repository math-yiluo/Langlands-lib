import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitIdentity
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanStep

/-! # Restricting a smooth Weyl integral and Jacquet cell to a split root -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  MeasureTheory RootFourier

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {F : Type*} [NontriviallyNormedField F] (ι : SL2.G F →ₜ* G)

/-- The inverse argument converts right covariance into left covariance. -/
def splitRead (ℓ : σ.Space →L[ℂ] ℂ) (f : P.normalizedInductionSmooth σ ν) (g : SL2.G F) : ℂ :=
  ℓ (f.val (ι g)⁻¹)

theorem continuous_splitRead (ℓ : σ.Space →L[ℂ] ℂ) (f : P.normalizedInductionSmooth σ ν) :
    Continuous (splitRead ι ℓ f) :=
  ℓ.continuous.comp ((P.continuous_of_mem_normalizedInductionSmooth f.property).comp
    ι.continuous.inv)

/-- The upper triangular action on a scalar coordinate of the inducing space. -/
structure SplitWeight (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (ℓ : σ.Space →L[ℂ] ℂ) (m : ℕ) (η : Fˣ → ℂˣ) (s : ℂ) : Prop where
  mem : ∀ (x : Fˣ) (y : F), ι (SL2.upper x y).val ∈ P.inducingSubgroup
  eigen : ∀ (x : Fˣ) (y : F) (v : σ.Space),
    ℓ (P.inducingRep σ ν ⟨_, mem x y⟩ v) =
      (η x : ℂ) * (‖(x : F)‖ : ℂ) ^ ((m : ℂ) * (s + 1)) * ℓ v

variable {ι} {ℓ : σ.Space →L[ℂ] ℂ}

theorem SplitWeight.upperLaw {m : ℕ} {η : Fˣ → ℂˣ} {s : ℂ}
    (h : SplitWeight ι σ ν ℓ m η s) (f : P.normalizedInductionSmooth σ ν) :
    Split.UpperLaw m η s (splitRead ι ℓ f) := by
  intro x y g
  let p : P.inducingSubgroup := ⟨_, h.mem x y⟩
  rw [splitRead, map_mul, mul_inv_rev]
  have he := P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν f.property (ι g)⁻¹ p⁻¹
  rw [inv_inv] at he
  exact (congrArg ℓ he).trans (h.eigen x y _)

variable [MeasurableSpace F] {μ : AdditiveHaarMeasure F}

/-- Coordinates for the Weyl quotient with the actual lift and measure. -/
structure SplitRoot (ι : SL2.G F →ₜ* G) (w : WeylLift P Q) [MeasurableSpace w.domain]
    (μ : AdditiveHaarMeasure F) (ξ : Measure w.domain) : Prop where
  lift : ι sl2Weyl = w.rep
  root : ∀ x : F, ι (sl2Upper x) ∈ radical Q
  measure : MeasurePreserving (fun x => (Quotient.mk _ (⟨_, root x⟩ : radical Q) : w.domain))
    μ.measure ξ

variable {w : WeylLift P Q} [MeasurableSpace w.domain] {ξ : Measure w.domain}
  {J : w.Operator σ ν}

theorem SplitRoot.intertwine (h : SplitRoot ι w μ ξ) (hJ : w.Realizes ξ J)
    (ℓ : σ.Space →L[ℂ] ℂ) (f : P.normalizedInductionSmooth σ ν) :
    SL2.intertwine μ (splitRead ι ℓ f) = splitRead (σ := w.act σ) ι ℓ (J f) := by
  funext g
  let q := fun x => (Quotient.mk _ (⟨_, h.root x⟩ : radical Q) : w.domain)
  have hq : MeasurePreserving q μ.measure ξ := h.measure
  have he (x : F) : splitRead ι ℓ f (SL2.chart x * g) = ℓ (w.kernel f (ι g)⁻¹ (q x)) := by
    simp only [splitRead, SL2.chart, map_mul, map_inv, mul_inv_rev, inv_inv, h.lift, q,
      WeylLift.kernel_mk, mul_assoc]
  obtain ⟨hi, hv⟩ := hJ f (ι g)⁻¹
  have hm := (ℓ.integrable_comp hi).aestronglyMeasurable
  rw [← hq.map_eq] at hm
  unfold SL2.intertwine
  simp_rw [he]
  rw [← integral_map hq.measurable.aemeasurable hm, hq.map_eq, ℓ.integral_comp_comm hi, hv]
  rfl

variable [MeasurableSpace G] {U : Subgroup G} {a : JacquetCell U} {χ : U →* ℂˣ}
  {ψ : UnitaryAdditiveCharacter F}

/-- Coordinates for the Jacquet cell. The long element appears on the right in the
smooth induced picture. -/
structure SplitCell (ι : SL2.G F →ₜ* G) (ψ : UnitaryAdditiveCharacter F)
    (μ : AdditiveHaarMeasure F) (a : JacquetCell U) (χ : U →* ℂˣ) where
  coord : F → a.domain
  measure : MeasurePreserving coord μ.measure a.μ
  argument : ∀ x, (coord x : G)⁻¹ * a.long = (ι (SL2.chart x))⁻¹
  character : ∀ x, (χ (Subgroup.inclusion a.le (coord x)) : ℂ)⁻¹ = ψ.complex (-x)

namespace SplitCell

variable (h : SplitCell ι ψ μ a χ)

include h in
theorem pull (f : P.normalizedInductionSmooth σ ν) (ℓ : σ.Space →L[ℂ] ℂ)
    (hi : Integrable (integrand a χ ℓ.toLinearMap f) a.μ) :
    Integrable (fun x => splitRead ι ℓ f (SL2.chart x) * ψ.complex (-x)) μ.measure ∧
    SL2.omega ψ μ (splitRead ι ℓ f) = ∫ y, integrand a χ ℓ.toLinearMap f y ∂a.μ := by
  have he : (fun x => splitRead ι ℓ f (SL2.chart x) * ψ.complex (-x)) =
      (fun x => integrand a χ ℓ.toLinearMap f (h.coord x)) := by
    funext x
    rw [integrand, h.argument, h.character]
    rfl
  unfold SL2.omega
  rw [he]
  refine ⟨h.measure.integrable_comp_of_integrable hi, ?_⟩
  have hm := hi.aestronglyMeasurable
  rw [← h.measure.map_eq] at hm
  rw [← integral_map h.measure.measurable.aemeasurable hm, h.measure.map_eq]

include h in
/-- Restrict the continuation in the compact picture along a line whose Iwasawa
height on the chart equals the logarithm of the squared row length. -/
theorem continuation {δ : P.ComplexDual}
    {Ω : ∀ z : ℂ, Whittaker.functionals U χ (Ind P σ (ν + z • δ))}
    {A : Set ℂ} (ho : Continues a χ σ (fun z => ν + z • δ) ℓ.toLinearMap Ω Set.univ A)
    (hp : ∃ z ∈ A, 0 < z.re)
    (hd : ∀ x, δ (P.iwasawaHeight (ι (SL2.chart x))⁻¹) = (Split.height x : ℂ))
    (f : P.normalizedInductionSmooth σ ν) :
    Split.Continuation ψ μ (splitRead ι ℓ f) Split.height
      (fun z => (Ω z).val (flatTransport σ ν (ν + z • δ) f)) := by
  let p := fun z : ℂ => ν + z • δ
  let H := fun z : ℂ => flatTransport σ ν (p z) f
  have hf : Flat σ p H := by
    intro z k hk
    exact (flatTransport_compact σ ν (p z) f ⟨k, hk⟩).trans
      (flatTransport_compact σ ν (p 0) f ⟨k, hk⟩).symm
  have hh := ho.analytic H hf
  obtain ⟨z, hz, hz'⟩ := hp
  refine ⟨hh.mono (Set.subset_univ _), (hh 0 (Set.mem_univ _)).continuousAt.continuousWithinAt,
    z, hz', ?_⟩
  filter_upwards [ho.openRegion.mem_nhds hz] with w hw
  obtain ⟨hi, he⟩ := ho.integral w hw (H w)
  obtain ⟨hi', he'⟩ := h.pull (H w) ℓ hi
  have ht : Split.damped ψ (splitRead ι ℓ f) Split.height w =
      fun x => splitRead ι ℓ (H w) (SL2.chart x) * ψ.complex (-x) := by
    funext x
    have hx : (ν - p w) (P.iwasawaHeight (ι (SL2.chart x))⁻¹) = -w * (Split.height x : ℂ) := by
      let X := P.iwasawaHeight (ι (SL2.chart x))⁻¹
      change ν X - (ν X + w * δ X) = _
      rw [show δ X = _ from hd x]
      ring
    simp only [Split.damped, splitRead, H, flatTransport_apply, hx, map_smul, smul_eq_mul, mul_assoc]
  rw [ht]
  exact ⟨hi', (he'.trans he).symm⟩

end SplitCell
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
