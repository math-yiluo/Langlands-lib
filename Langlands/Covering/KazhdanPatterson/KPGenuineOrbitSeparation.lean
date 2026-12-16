import Langlands.Covering.KazhdanPatterson.KPTraceCoverSupport
import Langlands.TraceFormula.OrbitalMeasureSeparation

/-! # Separating good orbital measures on anti-genuine tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Langlands.KazhdanPatterson
open MeasureTheory TraceFormula QuotientIntegration
open scoped CompactlySupported Classical

variable {A G E ι : Type*} [CommGroup A] [Group G] [Group E]
  [TopologicalSpace E] [IsTopologicalGroup E]

local notation "Q" x => LeftQuotient (twistedCentralizer (MonoidHom.id _) x)
local notation:max "O" x:max => twistedOrbitFunction (MonoidHom.id _) x id

/-- A family of good lifts over distinct projected conjugacy classes. The projection of each compact
set upstairs meets only finitely many of these classes. -/
structure KPGenuineOrbitFamily (p : E →* G) (κ : A →* E) (γ : ι → E) : Prop where
  injective : Function.Injective κ
  kernel : ∀ a, p (κ a) = 1
  good : ∀ i, IsGoodCoverElement p (γ i)
  separate : ∀ i j, IsConj (p (γ i)) (p (γ j)) → i = j
  finite : ∀ K : Set E, IsCompact K → {i | ∃ x ∈ K, IsConj (p (γ i)) (p x)}.Finite

namespace KPGenuineOrbitFamily
variable {p : E →* G} {κ : A →* E} {γ : ι → E} (D : KPGenuineOrbitFamily p κ γ)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem project_conj (a : A) (i : ι) (x : E) (hk : ∀ b, p (κ b) = 1) :
    IsConj (p (γ i)) (p (κ a * (x⁻¹ * γ i * x))) := by
  refine isConj_iff.mpr ⟨(p x)⁻¹, ?_⟩
  simp only [map_mul, map_inv, inv_inv, hk, one_mul]

omit [IsTopologicalGroup E] in
include D in
theorem disjoint {i j : ι} {a b : A} (x y : E)
    (he : κ a * (x⁻¹ * γ i * x) = κ b * (y⁻¹ * γ j * y)) : i = j ∧ a = b := by
  have hj := project_conj (γ := γ) a i x D.kernel
  rw [he] at hj
  have hij := D.separate i j (hj.trans (project_conj b j y D.kernel).symm)
  subst j
  have hp := congrArg p he
  simp only [map_mul, map_inv, D.kernel, one_mul] at hp
  have hc : Commute (p (x * y⁻¹)) (p (γ i)) := by
    rw [map_mul, map_inv]
    change p x * (p y)⁻¹ * p (γ i) = p (γ i) * (p x * (p y)⁻¹)
    calc
      _ = p x * ((p y)⁻¹ * p (γ i) * p y) * (p y)⁻¹ := by group
      _ = _ := by rw [← hp]; group
  have ec := (D.good i _ hc).eq
  have eo : x⁻¹ * γ i * x = y⁻¹ * γ i * y := by
    calc
      _ = x⁻¹ * (γ i * (x * y⁻¹)) * y := by group
      _ = _ := by rw [← ec]; group
  rw [eo] at he
  exact ⟨rfl, D.injective (mul_right_cancel he)⟩

section Average
variable [Fintype A] (κ : A →* E) (ε : FaithfulCoefficientCharacter A)

/-- The unnormalized character sum of the left translates of a compact test. -/
def average (f : C_c(E, ℂ)) : C_c(E, ℂ) :=
  ∑ a : A, (ε.val a : ℂ) • f.comp (Homeomorph.mulLeft (κ a)).toCocompactMap

theorem average_apply (f : C_c(E, ℂ)) (x : E) :
    average κ ε f x = ∑ a : A, (ε.val a : ℂ) * f (κ a * x) := by
  rw [average, CompactlySupportedContinuousMap.sum_apply]
  rfl

theorem antiGenuine_average (f : C_c(E, ℂ)) : kpTraceAntiGenuine κ ε (average κ ε f) := by
  intro b x
  rw [average_apply, average_apply,
    ← Equiv.sum_comp (Equiv.mulRight b) (fun a => (ε.val a : ℂ) * f (κ a * x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (ε.val a : ℂ) * f (κ a * (κ b * x)) =
    _ * ((ε.val (a * b) : ℂ) * f (κ (a * b) * x))
  rw [map_mul ε.val, map_mul κ, mul_assoc (κ a), ← mul_assoc _ _ (f _), ← Units.val_mul, mul_comm (ε.val a),
    inv_mul_cancel_left]

end Average

variable [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [∀ i, MeasurableSpace (Q (γ i))] [∀ i, BorelSpace (Q (γ i))]
  {ν : ∀ i, Measure (Q (γ i))}

omit [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private theorem orbit_continuous (z : E) : Continuous (O z) := by
  apply continuous_quot_lift
  exact (continuous_inv.mul continuous_const).mul continuous_id

omit [LocallyCompactSpace E] [SecondCountableTopology E] in
private theorem finite_translate (i : ι) (a : A)
    (hf : IsFiniteMeasureOnCompacts ((ν i).map (O (γ i)))) :
    IsFiniteMeasureOnCompacts ((ν i).map (fun x => κ a * O (γ i) x)) := by
  let e := Homeomorph.mulLeft (κ a)
  change IsFiniteMeasureOnCompacts ((ν i).map (e ∘ O (γ i)))
  rw [← Measure.map_map e.continuous.measurable (orbit_continuous _).measurable]
  refine ⟨fun K hK => ?_⟩
  rw [Measure.map_apply e.continuous.measurable hK.measurableSet]
  exact (e.isCompact_preimage.mpr hK).measure_lt_top

include D in
/-- A vanishing sum over good lifts on anti-genuine tests separates all coefficients. -/
theorem eq_zero [Finite A] (ε : FaithfulCoefficientCharacter A) (hν : ∀ i, ν i ≠ 0)
    (hf : ∀ i, IsFiniteMeasureOnCompacts ((ν i).map (O (γ i)))) {c : ι → ℂ}
    (h : ∀ f : C_c(E, ℂ), kpTraceAntiGenuine κ ε f →
      ∑' i, c i * orbitalIntegral (γ i) (ν i) f = 0) (i : ι) : c i = 0 := by
  let := Fintype.ofFinite A
  let π (t : ι × A) (x : Q (γ t.1)) := κ t.2 * O (γ t.1) x
  let ρ (t : ι × A) := ν t.1
  let b (t : ι × A) := c t.1 * (ε.val t.2 : ℂ)
  have hπ (t : ι × A) : Continuous (π t) := continuous_const.mul (orbit_continuous _)
  have hm (t : ι × A) : IsFiniteMeasureOnCompacts ((ρ t).map (π t)) :=
    finite_translate (κ := κ) t.1 t.2 (hf t.1)
  have hd (t u : ι × A) (htu : t ≠ u) (x : Q (γ t.1)) (y : Q (γ u.1)) : π t x ≠ π u y := by
    induction x using Quotient.inductionOn with | h x =>
    induction y using Quotient.inductionOn with | h y =>
    intro he
    obtain ⟨h₁, h₂⟩ := D.disjoint (i := t.1) (j := u.1) (a := t.2) (b := u.2) x y he
    exact htu (Prod.ext h₁ h₂)
  suffices b (i, 1) = 0 by simpa [b] using this
  refine HasSeparatingSets.eq_zero_of_maps (ν := ρ) (π := π) (c := b)
    (fun t => hν t.1) hπ hd (fun f => ?_) (i, 1)
  let F (t : ι × A) := b t * ∫ x, f (π t x) ∂ρ t
  have hs : Summable F := by
    apply summable_of_hasFiniteSupport
    refine ((D.finite _ f.hasCompactSupport).prod (Set.finite_univ (α := A))).subset ?_
    intro t ht
    refine ⟨?_, Set.mem_univ _⟩
    by_contra hl
    have hz (x : Q (γ t.1)) : f (π t x) = 0 := by
      induction x using Quotient.inductionOn with | h x =>
      by_contra hx
      exact hl ⟨_, subset_tsupport f (show π t (Quotient.mk _ x) ∈ Function.support f from hx),
        project_conj t.2 t.1 x D.kernel⟩
    exact ht (by simp [F, hz])
  have hi (j : ι) : ∑' a : A, F (j, a) = c j * orbitalIntegral (γ j) (ν j) (average κ ε f) := by
    have he (x : Q (γ j)) : twistedOrbitFunction (MonoidHom.id E) (γ j) (average κ ε f) x =
        ∑ a, (ε.val a : ℂ) * f (π (j, a) x) := by
      induction x using Quotient.inductionOn with | h x =>
      exact average_apply κ ε f _
    have hint (a : A) : Integrable (fun x => (ε.val a : ℂ) * f (π (j, a) x)) (ν j) := by
      apply Integrable.const_mul
      exact (integrable_map_measure f.continuous.aestronglyMeasurable
        (hπ (j, a)).measurable.aemeasurable).mp (f.integrable (μ := (ρ (j, a)).map (π (j, a))))
    rw [tsum_fintype, orbitalIntegral, twistedOrbitalIntegral, funext he,
      integral_finsetSum _ (fun a _ => hint a), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, ← mul_assoc]
  have hz : ∑' t, F t = 0 := by
    rw [hs.tsum_prod]
    simp_rw [hi]
    exact h _ (antiGenuine_average κ ε f)
  exact hz ▸ hs.hasSum

end KPGenuineOrbitFamily
end Langlands.KazhdanPatterson
