import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCell
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralForms
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylHolomorphic

/-! # Jacquet continuation on the full exponent space -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {U : Subgroup G} {χ : U →* ℂˣ} {ν : ℂ → P.ComplexDual}

/-- A complex affine parametrization, allowing zero direction. -/
def ParameterLine (ν : ℂ → P.ComplexDual) : Prop :=
  ∃ x d : P.ComplexDual, ν = fun z => x + z • d

theorem ParameterLine.continuous (h : ParameterLine ν) : Continuous ν := by
  obtain ⟨x, d, rfl⟩ := h
  exact continuous_const.add (continuous_id.smul continuous_const)

theorem ParameterLine.weyl (h : ParameterLine ν) (w : WeylLift P Q) :
    ParameterLine (fun z => w.parameter (ν z)) := by
  obtain ⟨x, d, rfl⟩ := h
  exact ⟨w.parameter x, w.parameter d, rfl⟩

variable [MeasurableSpace G] {c : JacquetCell U} {ω : Module.Dual ℂ σ.Space}
  {Ω Ω' : ∀ x, Whittaker.functionals U χ (Ind P σ x)}

/-- Agreement with the Jacquet integral in a translated chamber, together with
weak holomorphy along every complex line in the compact picture. -/
structure EntireJacquet (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Module.Dual ℂ σ.Space)
    (Ω : ∀ x, Whittaker.functionals U χ (Ind P σ x)) : Prop where
  chamber : ∃ t : ℝ, ∀ x ∈ P.positiveConeTranslate t, ∀ F : P.normalizedInductionSmooth σ x,
    Integrable (integrand c χ ω F) c.μ ∧ (∫ n, integrand c χ ω F n ∂c.μ) = (Ω x).val F
  analytic : ∀ p : ℂ → P.ComplexDual, ParameterLine p →
    ∀ f : ∀ z, P.normalizedInductionSmooth σ (p z), Flat σ p f →
      AnalyticOnNhd ℂ (fun z => (Ω (p z)).val (f z)) Set.univ

namespace EntireJacquet

/-- Restrict to any line meeting a sufficiently deep chamber. -/
theorem restrict (h : EntireJacquet c χ σ ω Ω) :
    ∃ t : ℝ, ∀ p : ℂ → P.ComplexDual, ParameterLine p →
      (p ⁻¹' P.positiveConeTranslate t).Nonempty →
      Continues c χ σ p ω (fun z => Ω (p z)) Set.univ (p ⁻¹' P.positiveConeTranslate t) := by
  obtain ⟨t, ht⟩ := h.chamber
  exact ⟨t, fun p hp hn => ⟨Set.mem_univ _, isPreconnected_univ, isOpen_univ,
    Set.subset_univ _, (P.isOpen_positiveConeTranslate t).preimage hp.continuous, hn,
    fun z hz => ht (p z) hz, h.analytic p hp⟩⟩

omit [MeasurableSpace G] in
private theorem reaches (x : P.ComplexDual) {t : ℝ} {y : P.ComplexDual}
    (hy : y ∈ P.positiveConeTranslate t) :
    (fun z : ℂ => x + z • (y - x)) 1 ∈ P.positiveConeTranslate t := by
  simpa only [one_smul, add_sub_cancel] using hy

theorem unique (h : EntireJacquet c χ σ ω Ω) (h' : EntireJacquet c χ σ ω Ω') : Ω = Ω' := by
  obtain ⟨t, ht⟩ := h.restrict
  obtain ⟨u, hu⟩ := h'.restrict
  obtain ⟨y, hy⟩ := P.nonempty_positiveConeTranslate (max t u)
  funext x
  let p := fun z : ℂ => x + z • (y - x)
  have hp : ParameterLine p := ⟨_, _, rfl⟩
  have ht' : p 1 ∈ P.positiveConeTranslate t :=
    reaches x (y := y) (fun a ha H hH => lt_of_le_of_lt (le_max_left t u) (hy a ha H hH))
  have hu' : p 1 ∈ P.positiveConeTranslate u :=
    reaches x (y := y) (fun a ha H hH => lt_of_le_of_lt (le_max_right t u) (hy a ha H hH))
  have he := (ht p hp ⟨1, ht'⟩).unique (hu p hp ⟨1, hu'⟩) ⟨1, ht', hu'⟩ (Set.mem_univ 0)
  have h0 : p 0 = x := by unfold p; rw [zero_smul, add_zero]
  rwa [h0] at he

theorem through (h : EntireJacquet c χ σ ω Ω) (x : P.ComplexDual) :
    ∃ (p : ℂ → P.ComplexDual) (A : Set ℂ), p 0 = x ∧ ParameterLine p ∧
      Continues c χ σ p ω (fun z => Ω (p z)) Set.univ A := by
  obtain ⟨t, ht⟩ := h.restrict
  obtain ⟨y, hy⟩ := P.nonempty_positiveConeTranslate t
  let p := fun z : ℂ => x + z • (y - x)
  exact ⟨p, _, by unfold p; rw [zero_smul, add_zero], ⟨x, y - x, rfl⟩,
    ht p ⟨x, y - x, rfl⟩ ⟨1, reaches x hy⟩⟩

/-- Smooth continuity at a given parameter uses a line to the convergence
chamber. The line for the operator comparison can be chosen independently. -/
theorem continuous_of_one (h : EntireJacquet c χ σ ω Ω) (hσ : σ.IsUnitary)
    (x : P.ComplexDual)
    (hω : Continuous[P.smoothInductionTopology σ x, inferInstance]
      (fun F : P.normalizedInductionSmooth σ x => ω (F.val 1))) :
    Continuous[P.smoothInductionTopology σ x, inferInstance] (Ω x).val := by
  obtain ⟨p, A, rfl, -, hc⟩ := h.through x
  exact hc.continuous_of_one hσ hω

theorem continuous_of_finiteDimensional [FiniteDimensional ℂ σ.Space]
    (h : EntireJacquet c χ σ ω Ω) (hσ : σ.IsUnitary) (x : P.ComplexDual) :
    Continuous[P.smoothInductionTopology σ x, inferInstance] (Ω x).val := by
  obtain ⟨p, A, rfl, -, hc⟩ := h.through x
  exact hc.continuous_of_finiteDimensional hσ

end EntireJacquet
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
