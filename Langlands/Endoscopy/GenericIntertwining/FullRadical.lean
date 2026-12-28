import Langlands.Endoscopy.GenericIntertwining.RootModulus
import Mathlib.Topology.Metrizable.Urysohn

/-! # Unimodularity and the half character from a full Jacquet cell -/

noncomputable section
open MeasureTheory
open scoped NNReal

namespace Langlands.Endoscopy.GenericIntertwining

open HarmonicAnalysis HaarModulus Aubert.General

variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {D : Parabolic H}
    {B : Type*} [MeasurableSpace B] {ν : Measure B} {n : B → H}

namespace RadicalMeasure

/-- Use the pushforward already prescribed by the Jacquet integral
when its domain is the entire unipotent radical. -/
def ofDomain [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {N : Subgroup H} (hd : N = D.N) {r : B → N} {μ : Measure N} [μ.IsHaarMeasure]
    (hr : MeasurePreserving r ν μ) (he : ∀ x, (r x : H) = n x) :
    RadicalMeasure D n ν := by
  subst N
  let : LocallyCompactSpace D.N := D.closed.locallyCompactSpace
  have : SecondCountableTopology D.N := _root_.Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : RegularSpace D.N := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace D.N :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  have : SigmaCompactSpace D.N := inferInstance
  have hm (x : B) : n x ∈ D.N := (he x) ▸ (r x).property
  refine ⟨hm, μ, inferInstance,
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _, ?_⟩
  have h : (fun x => (⟨n x, hm x⟩ : D.N)) = r :=
    funext fun x => Subtype.ext (he x).symm
  rwa [h]

variable [MeasurableSpace D.N] [BorelSpace D.N]

open private RadicalMeasure.integral_conj RadicalMeasure.pull from
  Langlands.Endoscopy.GenericIntertwining.RootModulus

/-- Conjugation invariance can be tested in the root coordinates,
using one nonzero compact test and its conjugate. -/
theorem unimodular (c : RadicalMeasure D n ν) (ho : ∀ y : D.N, ∃ b, n b = y)
    (σ : B → B → B) (hc : ∀ b x, n x * n b = n b * n (σ b x))
    (hs : ∀ b (f : B → ℂ), Integrable f ν → Integrable (f ∘ σ b) ν →
      (∫ x, f (σ b x) ∂ν) = ∫ x, f x ∂ν) : IsUnimodularModulus D.N D.closed := by
  let : LocallyCompactSpace D.N := D.closed.locallyCompactSpace
  have := c.haar
  intro y
  obtain ⟨b, hb⟩ := ho y
  let g : Subgroup.normalizer (D.N : Set H) := ⟨y, Subgroup.le_normalizer y.2⟩
  let e := (normalizerConj D.N g).symm
  let r := fun x => (⟨n x, c.mem x⟩ : D.N)
  have he (x : B) : e (r x) = r (σ b x) := by
    apply Subtype.ext
    change (y : H)⁻¹ * n x * y = n (σ b x)
    rw [← hb, mul_assoc, hc, inv_mul_cancel_left]
  obtain ⟨f, hf⟩ := HaarLine.exists_integral_ne_zero c.μ
  have hi : Integrable (f ∘ r) ν := c.measure.integrable_comp_of_integrable
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
  have hg := RadicalMeasure.integral_conj c g f
  have hp := RadicalMeasure.pull c (fun y => f (e y)) (f.continuous.comp e.continuous)
  have hi' : Integrable ((f ∘ r) ∘ σ b) ν := by
    by_contra h
    have h0 := integral_undef h
    simp only [Function.comp_apply, ← he] at h0
    rw [hp, hg] at h0
    exact mul_ne_zero (by exact_mod_cast normalizerCharacter_ne_zero D.N g) hf h0
  have heq := hs b _ hi hi'
  simp only [Function.comp_apply, ← he] at heq
  rw [hp, hg, RadicalMeasure.pull c f f.continuous] at heq
  have h1 := mul_right_cancel₀ hf (heq.trans (one_mul _).symm)
  apply Units.ext
  change (normalizerCharacter D.N g : ℝ≥0) = 1
  exact_mod_cast h1

end RadicalMeasure

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {U : Subgroup H} {χ : U →* ℂˣ} {c : JacquetCell U}
    {F : Type*} [Field F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]

section Split
open GroupScheme.SplitExistence SL2

theorem SplitCell.torus {ι : G F →* H} {ψ : UnitaryAdditiveCharacter F}
    {dx : AdditiveHaarMeasure F} (r : SplitCell c χ ι ψ dx)
    (hd : c.domain = D.N) (hm : ∀ a, ι (sl2Diag a) ∈ D.M) :
    RootTorus D (fun a => ι (sl2Diag a)) := by
  have := c.haar
  let a := RadicalMeasure.ofDomain hd r.measure r.coordinate
  apply a.split hm
  refine a.unimodular ?_ (fun _ x => x) ?_ (fun _ _ _ _ => rfl)
  · intro y
    obtain ⟨x, hx⟩ := r.onto ⟨y, hd.symm ▸ y.2⟩
    exact ⟨x, (r.coordinate x).symm.trans (congrArg Subtype.val hx)⟩
  · intro b x
    rw [← map_mul, ← map_mul, ← sl2Upper_add, ← sl2Upper_add, add_comm]

end Split

section Unitary
open SU21
variable {E : Type*} [Field E] [CharZero E] [CharZero F] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [IsModuleTopology F E] [MeasurableSpace E] [BorelSpace E]

/-- On the multipliable radical the inner conjugation leaves the first
variable fixed and translates the central coordinate in each fibre. -/
theorem UnitaryCell.torus {ι : group F E →* H} {ψ : UnitaryAdditiveCharacter E}
    {dx : AdditiveHaarMeasure E} {dy : AdditiveHaarMeasure (TraceZero F E)}
    [SFinite dx.measure] [SFinite dy.measure] (r : UnitaryCell c χ ι ψ dx dy)
    (hd : c.domain = D.N) (hm : ∀ a, ι (m F E a) ∈ D.M) :
    RootTorus D (fun a => ι (m F E a)) := by
  have := c.haar
  let a := RadicalMeasure.ofDomain hd r.measure r.coordinate
  apply a.unitary hm
  let σ (b x : E × TraceZero F E) := (x.1, x.2 + (skew F x.1 b.1 - skew F b.1 x.1))
  refine a.unimodular ?_ σ ?_ ?_
  · intro y
    obtain ⟨x, hx⟩ := r.onto ⟨y, hd.symm ▸ y.2⟩
    exact ⟨x, (r.coordinate x).symm.trans (congrArg Subtype.val hx)⟩
  · intro b x
    dsimp only [σ]
    rw [← map_mul, ← map_mul, n_mul, n_mul, add_comm x.1 b.1]
    congr 2
    abel
  · intro b f hi hi'
    rw [integral_prod (fun x => f (σ b x)) hi', integral_prod f hi]
    apply integral_congr_ae
    filter_upwards with x
    exact integral_add_right_eq_self (fun y => f (x, y)) (skew F x b.1 - skew F b.1 x)

end Unitary
end Langlands.Endoscopy.GenericIntertwining
