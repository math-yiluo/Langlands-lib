import Langlands.Representation.RealReductive.Bridge.BasicDataCentralCharacter
import Langlands.Representation.RealReductive.InducedTraceHolomorphyStatement
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Analysis.OperatorTraceProof

/-! # Covariant traces of basic representations along a line

Traces on a subgroup are unique, and a character by which a subgroup acts on a nonzero
continuous Hilbert representation is continuous. For basic data `(P, δ, ν₀)` whose parameter
satisfies the covariance condition on the central split Lie algebra, and a direction `α` that
vanishes there, the covariant trace of a test function on `π_{δ, ν₀ + s α}` is an entire
function of `s ∈ ℂ`, by the holomorphy of induced traces. -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean MeasureTheory
open scoped InnerProductSpace

universe u v w

section Trace

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The trace on a subgroup is unique: the integrated operator is determined by its values. -/
theorem HasTraceOn.unique {π : G →* (V →L[ℂ] V)} {H : Subgroup G} [MeasurableSpace H]
    [BorelSpace H] {μ : Measure H} {f : G → ℂ} {c c' : ℂ} (h : HasTraceOn π H μ f c)
    (h' : HasTraceOn π H μ f c') : c = c' := by
  obtain ⟨T, -, rfl, hT⟩ := h
  obtain ⟨T', -, rfl, hT'⟩ := h'
  have hTT : T = T' := ContinuousLinearMap.ext fun x => (hT x).2.trans (hT' x).2.symm
  rw [hTT]

/-- On a zero space every test function has trace zero. -/
theorem HasTraceOn.zero_of_subsingleton [Subsingleton V] (π : G →* (V →L[ℂ] V))
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ) :
    HasTraceOn π H μ f 0 := by
  refine ⟨0, Langlands.Analysis.OperatorIdeals.isTraceClass_zero,
    Langlands.Analysis.OperatorIdeals.operatorTrace_zero, fun x => ⟨?_, Subsingleton.elim _ _⟩⟩
  have hz : (fun h : H => f (h : G) • π (h : G) x) = 0 := funext fun _ => Subsingleton.elim _ _
  rw [hz]
  exact integrable_zero _ _ _

omit [CompleteSpace V] in
/-- A character by which a subgroup acts on a nonzero continuous representation by scalars is
continuous: its values are the coefficients `⟪x, π(a) x⟫ / ⟪x, x⟫` of a nonzero vector. -/
theorem continuous_of_action_eq_smul [IsTopologicalGroup G] [Nontrivial V] {π : G →* (V →L[ℂ] V)}
    (hπ : IsContinuousRepresentation π) (S : Subgroup G) (c : S →* ℂˣ)
    (hc : ∀ (a : S) (x : V), π a x = (c a : ℂ) • x) : Continuous c := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hxx : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx
  have hval : ∀ a : S, (c a : ℂ) = ⟪x, π a x⟫_ℂ / ⟪x, x⟫_ℂ := fun a => by
    rw [hc a x, inner_smul_right, mul_div_assoc, div_self hxx, mul_one]
  have horbit : Continuous fun a : S => π (a : G) x :=
    hπ.comp ((continuous_subtype_val).prodMk continuous_const)
  have hcont : Continuous fun a : S => (c a : ℂ) := by
    simp_rw [hval]
    exact (continuous_const.inner horbit).div_const _
  refine Units.continuous_iff.mpr ⟨hcont, ?_⟩
  have hinv : (fun a : S => ((c a)⁻¹ : ℂˣ).val) = fun a => (c a⁻¹ : ℂ) := by
    funext a
    rw [map_inv]
  change Continuous fun a : S => ((c a)⁻¹ : ℂˣ).val
  rw [hinv]
  exact hcont.comp continuous_inv

end Trace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- **Covariant traces along a line are entire.** For basic data `(P, δ, ν₀)` of a group of
inner type, a continuous character `χ` of the split component with
`exp ν₀(H) = χ(exp H)⁻¹` on the central split Lie algebra, and a direction `α` vanishing on the
central split Lie algebra, the trace of a covariant test function on `π_{δ, ν₀ + s α}` is an
entire function of `s`. -/
theorem ParabolicPair.exists_lineTrace
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (hR : R.IsInnerType) (hS91 : InducedTraceHolomorphyStatement.{u, v, w} R)
    (P : ParabolicPair R) {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
    {ν₀ : P.ComplexDual} (hδ : P.IsBasicData δ ν₀) (χ : R.splitComponent →* ℂˣ)
    (hχ : Continuous χ)
    (hcov : ∀ H : R.lieSplitComponent, Complex.exp (ν₀ (P.centralSplitInclusion H)) =
      (χ ⟨R.exp H.val, ⟨H.val, H.property, rfl⟩⟩ : ℂ)⁻¹)
    (α : P.ComplexDual) (hα : ∀ H, α (P.centralSplitInclusion H) = 0)
    (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure) (f : TestFunction R χ) :
    ∃ T : ℂ → ℂ, Differentiable ℂ T ∧ ∀ s : ℂ,
      HasTraceOn (P.normalizedInduction δ (ν₀ + s • α)).action R.zeroGroup μ f (T s) := by
  obtain ⟨-, h2⟩ := hS91 hR P δ hδ.isIrreducible hδ.isUnitary
  obtain ⟨t, ht, htr⟩ := h2 χ hχ ν₀ hcov μ hμ f
  let a : P.centralSplitAnnihilator := ⟨α, hα⟩
  refine ⟨fun s => t (s • a), ht.comp (differentiable_id.smul_const a), fun s => ?_⟩
  exact htr (s • a)

end Langlands.RealReductive
