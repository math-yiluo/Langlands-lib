import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOrbitWords
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSmoothTests

/-! # The translated flat action and growth in the smooth induction topology -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Metric _root_.MeasureTheory
open private exists_coordinates_dual from Langlands.Endoscopy.GenericIntertwining.ArchimedeanSmoothTests

universe u v b

/-- Polynomial growth in a seminorm on the parameter disk of radius two.
The exponent is uniform over the inputs, while the coefficient can depend on the input. -/
def PolynomialSeminormBound {E I G : Type*} [AddCommGroup E] [Module ℂ E]
    (s : G → ℝ) (F : I → G → ℂ → E) (p : Seminorm ℂ E) : Prop :=
  ∃ m : ℕ, ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ g,
    ∀ z ∈ ball (0 : ℂ) 2, p (F i g z) ≤ s g ^ m * C

private theorem moderate_coordinates {E B ι I G : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (e : E →ₗ[ℂ] (ι → B)) (he : _root_.Topology.IsInducing e)
    (s : G → ℝ) (hs : ∀ g, 1 ≤ s g) (F : I → G → ℂ → E)
    (hw : ∀ w, ∃ m : ℕ, ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ g,
      DifferentiableOn ℂ (fun z => e (F i g z) w) (ball 0 2) ∧
      ∀ z ∈ ball (0 : ℂ) 2, ‖e (F i g z) w‖ ≤ s g ^ m * C)
    (r : Seminorm ℂ E) (hr : Continuous r) :
    ∃ m : ℕ, ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ g,
      (∀ L : E →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => L (F i g z)) (ball 0 2)) ∧
      ∀ z ∈ ball (0 : ℂ) 2, r (F i g z) ≤ s g ^ m * C := by
  have hd (i : I) (g : G) (L : E →L[ℂ] ℂ) :
      DifferentiableOn ℂ (fun z => L (F i g z)) (ball 0 2) := by
    obtain ⟨t, T, hT⟩ := exists_coordinates_dual e he L.toLinearMap L.continuous
    change DifferentiableOn ℂ (fun z => L.toLinearMap (F i g z)) _
    simp_rw [hT]
    refine DifferentiableOn.fun_sum fun j _ => ?_
    obtain ⟨m, hm⟩ := hw j.val
    obtain ⟨C, _, hC⟩ := hm i
    exact (T j).differentiable.comp_differentiableOn (hC g).1
  let bound := PolynomialSeminormBound s F
  suffices h : bound r by
    obtain ⟨m, hm⟩ := h
    refine ⟨m, fun i => ?_⟩
    obtain ⟨C, hC, h⟩ := hm i
    exact ⟨C, hC, fun g => ⟨hd i g, h g⟩⟩
  have hπ := withSeminorms_pi (E := fun _ : ι => B)
    (κ := fun _ => Unit) (p := fun _ _ => normSeminorm ℂ B)
    (fun _ => norm_withSeminorms ℂ B)
  refine Seminorm.induction_add_of_continuous (he.withSeminorms hπ)
    (motive := bound) ?_ ?_ ?_ ?_ ?_ hr
  · rintro ⟨w, _⟩
    obtain ⟨m, hm⟩ := hw w
    refine ⟨m, fun i => ?_⟩
    obtain ⟨C, hC, h⟩ := hm i
    exact ⟨C, hC, fun g => (h g).2⟩
  · exact ⟨0, fun _ => ⟨0, le_rfl, fun _ _ _ => by simp⟩⟩
  · rintro p q ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, fun i => ?_⟩
    obtain ⟨C, hC, h⟩ := hm i
    obtain ⟨D, hD, h'⟩ := hn i
    refine ⟨C+D, add_nonneg hC hD, fun g z hz => ?_⟩
    change p _ + q _ ≤ s g ^ max m n * (C+D)
    rw [mul_add]
    exact add_le_add ((h g z hz).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (hs g) (le_max_left _ _)) hC))
      ((h' g z hz).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (hs g) (le_max_right _ _)) hD))
  · rintro p q hpq ⟨m, hm⟩
    refine ⟨m, fun i => ?_⟩
    obtain ⟨C, hC, h⟩ := hm i
    exact ⟨C, hC, fun g z hz => (hpq _).trans (h g z hz)⟩
  · rintro p a ⟨m, hm⟩
    refine ⟨m, fun i => ?_⟩
    obtain ⟨C, hC, h⟩ := hm i
    refine ⟨a * C, mul_nonneg a.coe_nonneg hC, fun g z hz => ?_⟩
    exact (mul_le_mul_of_nonneg_left (h g z hz) a.coe_nonneg).trans (le_of_eq (mul_left_comm _ _ _))

attribute [local instance high] ParabolicPair.smoothInductionUniformSpace
  ParabolicPair.smoothInductionTopology

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R}

/-- Uniform moderate growth on a parameter disk and weak holomorphy for translation
in the fixed smooth model. -/
theorem ParameterLine.moderateFlatAction {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
    {p : ℂ → P.ComplexDual} (hp : ParameterLine p) (hu : σ.IsUnitary) :
    ModerateFlatAction σ p := by
  let : CompactSpace ↥(R.coverMaximalCompact (MonoidHom.id G)) :=
    inferInstanceAs (CompactSpace ↥R.maximalCompact)
  let e : P.normalizedInductionSmooth σ (p 0) →ₗ[ℂ]
      (List ↥R.lieAlgebra → C(R.maximalCompact, σ.Space)) :=
    coverInducedSectionWordMap (MonoidHom.id G) P (P.idCoverRep σ) (p 0)
  have he : _root_.Topology.IsInducing e :=
    isInducing_coverInducedSectionWordMap (MonoidHom.id G) P (P.idCoverRep σ) (p 0)
  let I := {f : ∀ z, P.normalizedInductionSmooth σ (p z) // Flat σ p f}
  let F := fun i : I => flatOrbit σ p i.val
  intro r hr
  have h := moderate_coordinates e he R.algebraicScale R.one_le_algebraicScale F
    (fun w => by
      obtain ⟨m, hm⟩ := CompactWordEstimate.flatOrbit_word hp hu w
      exact ⟨m, fun i => hm i.val i.property⟩) r hr
  obtain ⟨m, hm⟩ := h
  exact ⟨m, fun f hf => hm ⟨f, hf⟩⟩

variable [MeasurableSpace G] [BorelSpace G] {B : ParabolicPair R} {Q : ParabolicPair P.zeroLevi}
  {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup}
  {U : Subgroup G} {χ : U →* ℂˣ} {V : Subgroup P.zeroLeviSubgroup}
  {ψ : V →* ℂˣ} {a : JacquetCell V} {c d : JacquetCell U} {ω : Module.Dual ℂ σ.Space}
  {L : ∀ t, Whittaker.functionals V ψ (Ind Q σ t)}
  {Ω : ∀ t, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ) t)}

theorem EntireJacquet.innerLineBounds (hL : EntireJacquet a ψ σ ω L)
    (hu : σ.IsUnitary) (hs : SmoothWhittaker a ψ σ ω) (hc : GenericCell B P c χ)
    (x : Q.ComplexDual) : InnerLineBounds c χ x L := by
  have h := hL.polynomial_of_action hu hs x
    (fun _ hp => hp.moderateFlatAction (WeylLift.refinement_unitary hu))
  exact (h.bounded hc.opposite hc.compact).bounds hc.outerDecay hL hu hs hc.continuous hc.unitary

/-- For a generic outer cell the inner line bounds in heredity follow from
unitarity and smoothness of the inducing functional. -/
theorem CellProduct.jacquetStages_of_generic [SFinite a.μ] (p : CellProduct a c d ψ χ)
    (hm : MeasurePreserving p.chart (a.μ.prod c.μ) d.μ) (hc : GenericCell B P c χ)
    (hu : σ.IsUnitary) (hs : SmoothWhittaker a ψ σ ω)
    (ht : SmoothWhittaker d χ (P.refinementCoefficient Q σ) ω)
    (hL : EntireJacquet a ψ σ ω L)
    (hΩ : EntireJacquet d χ (P.refinementCoefficient Q σ) ω Ω) (x : Q.ComplexDual) :
    Nonempty (JacquetStages c χ σ x (L x).val Ω) :=
  p.jacquetStages hm ht hL hΩ (hL.innerLineBounds hu hs hc x)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
