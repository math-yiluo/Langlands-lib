import Langlands.Endoscopy.GenericIntertwining.CompactDifference
import Langlands.Endoscopy.GenericIntertwining.RankOneRestriction
import Langlands.Endoscopy.SU21.WhittakerProof
import Langlands.Endoscopy.SU21.EntireSectionProof

/-! # Jacquet tests in a multipliable root chart -/

noncomputable section
open MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining

open HarmonicAnalysis SU21

set_option maxHeartbeats 800000

variable {H : Type*} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [MeasurableSpace H]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {U K : Subgroup H}
    {D : Parabolic H} {c : JacquetCell U} {χ : U →* ℂˣ}
    {F E : Type*} [Field F] [Field E] [CharZero E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [MeasurableSpace E] [BorelSpace E]
    {ψ : UnitaryAdditiveCharacter E} {dx : AdditiveHaarMeasure E}
    {dy : AdditiveHaarMeasure (TraceZero F E)} {ι : group F E →* H}

/-- Coordinates with the trace-zero group as the second variable. -/
structure UnitaryCell (c : JacquetCell U) (χ : U →* ℂˣ) (ι : group F E →* H)
    (ψ : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) where
  continuous : Continuous ι
  long : c.long = ι (w F E)
  root : E × TraceZero F E → c.domain
  onto : Function.Surjective root
  coordinate : ∀ b, (root b : H) = ι (n b.1 b.2)
  measure : MeasurePreserving root (dx.measure.prod dy.measure) c.μ
  character : ∀ b, (χ (Subgroup.inclusion c.le (root b)) : ℂ) = ψ.complex b.1

/-- Covariance of the scalar inducing coordinate with the inverse
middle ratio and the normalized absolute power. -/
structure UnitaryWeight (D : Parabolic H) (π : Representation ℂ D.M V)
    (ω : Module.Dual ℂ V) (ι : group F E →* H) (η : Quasicharacter E)
    (δ : ContinuousMonoidHom (normOne F E) ℂˣ) (s : ℂ) : Prop where
  mem : ∀ (a : Eˣ) (b : E) (d : TraceZero F E), ι (m F E a * n b d) ∈ D.P
  weight : ∀ (a : Eˣ) (b : E) (d : TraceZero F E) (v : V),
    ω (twist D.half.toMonoidHom (π.comp D.split.projection)
      ⟨_, mem a b d⟩ v) =
      (η a : ℂ) * (δ ((ratio F a)⁻¹) : ℂ) * TateRecovery.absPower a (s + 1) * ω v

variable {π : Representation ℂ D.M V} {ω : Module.Dual ℂ V}
    {η : Quasicharacter E} {δ : ContinuousMonoidHom (normOne F E) ℂˣ} {s : ℂ}

omit [MeasurableSpace H] [MeasurableSpace E] [BorelSpace E] in
theorem UnitaryWeight.section_of (h : UnitaryWeight D π ω ι η δ s) (hi : Continuous ι)
    (f : D.sections π) : (fun g => ω (D.eval π f (ι g))) ∈ induced s η δ := by
  refine ⟨((Induction.eval_isLocallyConstant D.P _ f).comp_continuous hi).comp ω, ?_⟩
  intro a b d g
  dsimp only
  rw [map_mul]
  exact (congrArg ω (f.1.2 ⟨_, h.mem a b d⟩ (ι g))).trans (h.weight a b d _)

namespace UnitaryCell

variable [CharZero F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [FiniteDimensional F E] [IsModuleTopology F E] [MeasurableSpace F] [BorelSpace F]
    (r : UnitaryCell c χ ι ψ dx dy)

def shift (t : E) : U := Subgroup.inclusion c.le (r.root (t, 0))

theorem compact_difference (hw : UnitaryWeight D π ω ι η δ s)
    (hη : ∀ a, ‖(η a : ℂ)‖ = 1) (hδ : ∀ a, ‖(δ a : ℂ)‖ = 1)
    (f : D.sections π) {t : E} (ht : ψ.complex t ≠ 1) :
    HasCompactSupport (c.integrand χ D π ω (D.difference π (r.shift t) f)) := by
  let j (g : group F E) := ω (D.eval π f (ι g))
  have hj : j ∈ induced s η δ := hw.section_of r.continuous f
  obtain ⟨_, -, -, -, h⟩ := whittakerStatement F E ψ dx dy η δ hη hδ s
  have hc := ((h j hj).2 t ht).1
  have hr : Continuous r.root := by
    apply continuous_induced_rng.mpr
    exact (r.continuous.comp continuous_n).congr (fun b => (r.coordinate b).symm)
  refine HasCompactSupport.intro (hc.isCompact.image hr) ?_
  intro x hx
  obtain ⟨b, rfl⟩ := r.onto x
  have he : Function.uncurry (cell (rightN t 0 j - j) 1) b = 0 := by
    by_contra hb
    exact hx (Set.mem_image_of_mem r.root (subset_tsupport _ hb))
  simp only [Function.uncurry, cell, mul_one, Pi.sub_apply, rightN, j, map_mul, map_inv] at he
  have hu : (r.shift t : H) = ι (n t 0) := r.coordinate _
  rw [JacquetCell.integrand, Parabolic.difference_eval, r.long, r.coordinate, hu, map_sub,
    he, zero_mul]

variable {M : Type*} [Group M] [TopologicalSpace M] {ρ : Representation ℂ M V}
    {N N' : Subgroup H} {x : H} [MeasurableSpace (WeylQuotient N N' x)]
    {ξ : Measure (WeylQuotient N N' x)}
    {a : RankOneChart N N' x ξ (w F E) (fun b : E × TraceZero F E => n b.1 b.2)
      (dx.measure.prod dy.measure)} {ℓ : SmoothDual ρ}
    [BorelSpace H] {I : Type*} [Fintype I] {L : D.M →* Multiplicative (I → ℤ)}
    {q : ℝ} {b : ℂ → I → ℂ} {π₀ : Representation ℂ D.M V}
    {τ : ℂ → Representation ℂ D.M V} {Ω : ∀ z, Whittaker.functionals U χ (D.ind (τ z))}
    {S B : Set ℂ} [SFinite dx.measure] [SFinite dy.measure]

/-- The actual regularized Whittaker integral on the root subgroup.
The order of integration follows from integrability on the product. -/
theorem regular (r : UnitaryCell c χ a.ι ψ dx dy)
    (h : c.Continues χ D K τ ℓ.val Ω S B)
    (hτ : τ = fun z => unramifiedTwist π₀ L q (b z))
    (hb : ∀ i, AnalyticOnNhd ℂ (fun z => b z i) Set.univ)
    (ht : D.toLevi.HasFlatExtensions K τ) {z : ℂ} (hz : z ∈ S)
    (hw : UnitaryWeight D (τ z) ℓ.val a.ι η δ s)
    (hη : ∀ u, ‖(η u : ℂ)‖ = 1) (hδ : ∀ u, ‖(δ u : ℂ)‖ = 1)
    (f : D.sections (τ z)) {t : E} (hu : ψ.complex t ≠ 1) :
    regularWhittaker ψ dx dy t (a.read ℓ (D.eval _ f)) = (Ω z).val f := by
  let g := D.difference (τ z) (r.shift t) f
  have hI := h.difference_integral hτ hb ht hz (r.shift t) f
    (r.compact_difference hw hη hδ f hu)
  have hi : Integrable (fun y : c.domain => ℓ.val (D.eval (τ z) g ((a.ι (w F E))⁻¹ * (y : H))) *
      (χ (Subgroup.inclusion c.le y) : ℂ)⁻¹) c.μ := by
    rw [← r.long]
    exact hI.1
  have H₁ := a.jacquet ℓ r.root r.measure r.coordinate
    (fun y => (χ (Subgroup.inclusion c.le y) : ℂ)⁻¹) (w F E) (D.eval _ g) hi
  have e (v : E × TraceZero F E) :
      (χ (Subgroup.inclusion c.le (r.root v)) : ℂ)⁻¹ = ψ.complex (-v.1) := by
    rw [r.character, AddChar.map_neg_eq_inv]
  simp only [e] at H₁
  have he := (integral_prod _ H₁.1).symm.trans H₁.2
  rw [← r.long] at he
  have hv := he.trans hI.2
  rw [show (χ (r.shift t) : ℂ) = ψ.complex t from r.character (t, 0)] at hv
  have eg : a.read ℓ (D.eval (τ z) g) =
      rightN t 0 (a.read ℓ (D.eval (τ z) f)) - a.read ℓ (D.eval (τ z) f) := by
    funext u
    have hu' : (r.shift t : H) = a.ι (n t 0) := r.coordinate _
    simp only [g, RankOneChart.read, Parabolic.difference_eval, hu', map_sub, Pi.sub_apply,
      rightN, map_mul]
  rw [eg] at hv
  unfold regularWhittaker whittaker cell
  simp only [mul_one]
  rw [hv, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hu)]

theorem source (r : UnitaryCell c χ a.ι ψ dx dy)
    (h : c.Continues χ D K τ ℓ.val Ω S B)
    (hτ : τ = fun z => unramifiedTwist π₀ L q (b z))
    (hb : ∀ i, AnalyticOnNhd ℂ (fun z => b z i) Set.univ)
    (ht : D.toLevi.HasFlatExtensions K τ) {z : ℂ} (hz : z ∈ S)
    (hw : UnitaryWeight D (τ z) ℓ.val a.ι η δ s)
    (hη : ∀ u, ‖(η u : ℂ)‖ = 1) (hδ : ∀ u, ‖(δ u : ℂ)‖ = 1)
    (f : D.sections (τ z)) {t : E} (hu : ψ.complex t ≠ 1) (hs : 0 < s.re) :
    whittaker ψ dx dy (a.read ℓ (D.eval _ f)) = (Ω z).val f := by
  have hE := entireSection F E η δ hη hδ
  obtain ⟨R, hR, e⟩ := hE.1 s (a.read ℓ (D.eval _ f)) (hw.section_of r.continuous f)
  have eq := ((hE.2.2 ψ dx dy t hu R hR).2 s hs).2
  rw [e] at eq
  exact eq.symm.trans (r.regular h hτ hb ht hz hw hη hδ f hu)

end UnitaryCell
end Langlands.Endoscopy.GenericIntertwining
