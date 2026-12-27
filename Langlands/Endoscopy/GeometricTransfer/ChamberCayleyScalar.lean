import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyTrace
import Langlands.Representation.RealReductive.InvariantIntegralRegularityProof
import Langlands.Representation.RealReductive.RhoCoverOneSidedLimits

/-! # A common jump scalar and bounds on its products with transformed words -/

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped ContDiff ENNReal
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
open Langlands.RealReductive.Jump ArchOrbital.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w p q
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  {B : EllipticFamily charts} {x : A.Q}
  {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} {P' : Finset (H' →ₗ[ℝ] ℂ)}

local notation "E" => R.cartanZeroLieAlgebra H
local notation "U" => R.rhoCoverImaginaryRegularSet H P

/-- The weight-zero estimate of the regularity theorem. -/
theorem bounded_word (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan H)
    (hp : R.IsCartanPositiveSystem H P) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (h : Measure (R.cartanSubgroup H)) [h.IsHaarMeasure] [IsMulRightInvariant h]
    (ν : Measure (LeftQuotient (R.cartanSubgroup H))) (hc : IsCompatible (R.cartanSubgroup H) μ h ν)
    {f : R.zeroGroup → ℂ} (hf : R.schwartzSpace d f) {F : R.rhoCover H P → ℂ}
    (hs : R.IsRhoCoverSmoothOn H P U F)
    (he : ∀ y ∈ R.rhoCoverRegularSet H P, F y = R.invariantIntegral H P ν f y)
    (w : List E) : ∃ M : ℝ, ∀ y ∈ U, ‖R.rhoCoverIteratedDerivative H P w F y‖ ≤ M := by
  obtain ⟨-, -, hb, -⟩ := invariantIntegralRegularity 𝔸 G R hR H hh P hp d μ h ν hc
  obtain ⟨C, n, l, r, s, hC⟩ := hb w 0 le_rfl
  exact exists_norm_le_of_rhoCoverSchwartzSeminorm_lt_top
    ((hC f hf F hs he).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.sum_lt_top.mpr fun i _ => schwartzDerivativeSeminorm_lt_top hf _ _ _)))

namespace Wall
attribute [local instance] haar haarH haarH' right right'
variable (L : Wall R H H' P P')

/-- An arbitrary Schwartz function can be equipped with a smooth extension
on the transformed imaginary-regular locus. -/
theorem exists_test (f : R.zeroGroup → ℂ) (hf : R.schwartzSpace L.d f) :
    ∃ F : L.Test, F.f = f := by
  obtain ⟨φ, hs, he⟩ := (invariantIntegralRegularity 𝔸 G R L.connected H' L.cartan' P'
    L.pos' L.d L.μ L.h' L.ν' L.compatible').2.1 f hf
  exact ⟨⟨f, hf, φ, hs, he⟩, rfl⟩

def normalWord (F : L.Test) (w : List E) (t r : ℝ) : ℂ :=
  R.rhoCoverExtend H P (R.rhoCoverIteratedDerivative H P w (R.invariantIntegral H P L.ν F.f))
    (R.rhoCoverCurve H P (L.s t : R.cartanSubgroup H × ℂˣ) (r • L.T))

def transformedWord (F : L.Test) (w : List E) (t : ℝ) : ℂ :=
  w.foldr (Langlands.RealReductive.Jump.twist L.split L.axis L.project) F.extend (L.z t)

/-- One choice for all tests and words, with no continuity requirement. -/
def Factor (c : ℝ → ℂ) : Prop := ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (F : L.Test) (w : List E) (r l : ℂ),
  Tendsto (L.normalWord F w t) (𝓝[>] 0) (𝓝 r) → Tendsto (L.normalWord F w t) (𝓝[<] 0) (𝓝 l) →
  r - l = c t * L.transformedWord F w t

set_option maxHeartbeats 1600000

theorem exists_factor : ∃ c, L.Factor c := by
  classical
  let Good (t : ℝ) (a : ℂ) := ∀ (F : L.Test) (w : List E) (r l : ℂ),
    Tendsto (L.normalWord F w t) (𝓝[>] 0) (𝓝 r) → Tendsto (L.normalWord F w t) (𝓝[<] 0) (𝓝 l) →
    r - l = a * L.transformedWord F w t
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ a, Good t a := by
    filter_upwards [L.simple] with t ht
    obtain ⟨hs, hβ, he, hr⟩ := ht
    obtain ⟨c, _, hc⟩ := invariantIntegralJumpIdentity 𝔸 G R L.connected H L.cartan
      L.α L.imaginary L.T L.Y L.V L.normal L.plane L.bracket H' L.split L.project
      L.kernel L.vector L.formula L.cartan' P L.pos (L.s t) hs hβ P' L.pos' (L.z t) he hr
      L.d L.μ L.h L.ν L.h' L.ν' L.compatible L.compatible'
    exact ⟨c, fun F => hc F.f F.schwartz F.extend F.smooth F.agrees⟩
  refine ⟨fun t => if ht : ∃ a, Good t a then ht.choose else 0, ?_⟩
  filter_upwards [h] with t ht
  rw [dite_eq_left ht]
  exact ht.choose_spec

/-- Uniform bounds and existence for both ordinary normal limits of a fixed word. -/
theorem limits (F : L.Test) (w : List E) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r l : ℂ, ‖r - l‖ ≤ M ∧
      Tendsto (L.normalWord F w t) (𝓝[>] 0) (𝓝 r) ∧
      Tendsto (L.normalWord F w t) (𝓝[<] 0) (𝓝 l) := by
  obtain ⟨φ, hs, he⟩ := (invariantIntegralRegularity 𝔸 G R L.connected H L.cartan P L.pos
    L.d L.μ L.h L.ν L.compatible).2.1 F.f F.schwartz
  have hb := bounded_word L.connected L.cartan L.pos L.d L.μ L.h L.ν L.compatible F.schwartz hs he
  obtain ⟨M, hM⟩ := hb w
  refine ⟨M + M, ?_⟩
  filter_upwards [L.simple] with t ht
  have hp : ∀ β ∈ P, R.IsCartanRoot H β := fun β hβ => (L.pos.1 β).mpr (Or.inl hβ)
  obtain ⟨r, l, hr, hl⟩ := exists_tendsto_rhoCoverIteratedDerivative_of_wall L.connected L.cartan hp
    (R.invariantIntegral H P L.ν F.f) φ (L.s t) L.imaginary.1 L.T L.normal ht.1 ht.2.1 w hs he
    (hb (L.T :: w))
  refine ⟨r, l, ?_, hr, hl⟩
  obtain ⟨δ, hδ, hreg⟩ := exists_mul_exp_mem_rhoCoverRegularSet L.connected L.cartan hp
    (L.s t) L.imaginary.1 L.T L.normal ht.1 ht.2.1
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → ‖L.normalWord F w t r‖ ≤ M := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with u hu hne
    have hru : L.s t * R.rhoCoverExp L.connected L.cartan L.pos (u • L.T) ∈
        R.rhoCoverRegularSet H P := hreg u hne (by simpa [Real.norm_eq_abs] using hu)
    rw [normalWord, rhoCoverExtend_rhoCoverCurve L.connected L.cartan L.pos,
      ← regularEq L.connected L.cartan L.pos w he hru]
    exact hM _ fun β hβ _ => hru β hβ
  refine (norm_sub_le r l).trans (add_le_add (le_of_tendsto hr.norm ?_) (le_of_tendsto hl.norm ?_))
  · filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hu'
    exact hu (ne_of_gt hu')
  · filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hu'
    exact hu (ne_of_lt hu')

variable {L} {c : ℝ → ℂ}

theorem Factor.bound (hc : L.Factor c) (F : L.Test) (w : List E) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖c t‖ * ‖L.transformedWord F w t‖ ≤ M := by
  obtain ⟨M, h⟩ := L.limits F w
  refine ⟨M, ?_⟩
  filter_upwards [hc, h] with t he ht
  obtain ⟨r, l, hb, hr, hl⟩ := ht
  rwa [← norm_mul, ← he F w r l hr hl]

theorem Factor.word (hc : L.Factor c) {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ k * ‖c t‖ ≤ C)
    (F : L.Test) (h : ∀ l, B.Word x (fun t => R.rhoCoverIteratedDerivative H' P' l F.extend (L.z t)))
    (w : List E) (j : ℝ → ℂ) (hj : L.Trace F w j) : B.Word x j := by
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), L.z t ∈ R.rhoCoverImaginaryRegularSet H' P' :=
    L.simple.mono fun _ ht => ht.2.2.2
  have hw := word_twist B x L.connected L.cartan' L.pos' L.split L.axis L.project hz F.smooth h w
  refine (EllipticFamily.Word.mul c k C hC hp hw).congr ?_
  filter_upwards [hc, hj] with t he ht
  obtain ⟨r, l, hj', hr, hl⟩ := ht
  exact (hj'.trans (he F w r l hr hl)).symm

end Wall
end Langlands.Endoscopy.GeometricTransfer.Cayley
