import Langlands.Covering.KazhdanPatterson.KPTraceGelfand
import Langlands.Covering.KazhdanPatterson.KPArchAbelPowers
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # Translated operator symmetry for products of complex general linear groups -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Archimedean _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped MatrixOrder Matrix.Norms.Operator

variable {r : ℕ}
local notation "L" => GeneralLinear r ℂ

/-- A unitary matrix from the polar decomposition realizes conjugate transpose
within the same unitary double coset. -/
theorem star_double (g : L) : ∃ k ∈ unitaryCompact ℂ r, star g = k * g * k := by
  let H := CFC.sqrt (star g.val * g.val)
  have hH : star H = H := (CFC.sqrt_nonneg _).isSelfAdjoint
  have he : H * H = star g.val * g.val := CFC.sqrt_mul_sqrt_self _
  let U := H * (g⁻¹).val
  have hu : U ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    dsimp only [U]
    rw [star_mul, hH, ← mul_assoc, mul_assoc _ H H, he, mul_assoc, mul_assoc, Units.mul_inv,
      mul_one, ← star_mul, Units.mul_inv, star_one]
  refine ⟨Unitary.toUnits ⟨U,hu⟩,hu,Units.ext ?_⟩
  change star g.val = U * g.val * U
  rw [show U * g.val = H by rw [show U = H * (g⁻¹).val from rfl, mul_assoc, Units.inv_mul, mul_one]]
  dsimp only [U]
  rw [← mul_assoc, he, mul_assoc, Units.mul_inv, mul_one]

section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [Regular μ] [IsInvInvariant μ]

private theorem preserve (t : G ≃ₜ G) (ht : ∀ g h, t (g*h) = t h * t g)
    (ht' : Function.Involutive t) : MeasurePreserving t.toMeasurableEquiv μ μ := by
  have h1 : t 1 = 1 := by simpa using (mul_left_cancel (show t 1 * t 1 = t 1 * 1 by
    rw [← ht, one_mul, mul_one]))
  have hi (x : G) : t (x⁻¹) = (t x)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← ht, inv_mul_cancel, h1]
  let φ : G ≃ₜ* G := {
    (t.trans (Homeomorph.inv G)) with
    map_mul' := fun g h => by change (t (g*h))⁻¹ = (t g)⁻¹ * (t h)⁻¹; rw [ht, mul_inv_rev] }
  have he : φ.trans φ = ContinuousMulEquiv.refl G := by
    ext x
    change (t (t x)⁻¹)⁻¹ = x
    rw [hi, ht', inv_inv]
  have hφ : mulEquivHaarChar φ = 1 := by
    apply (mul_self_inj (mulEquivHaarChar_pos φ).le zero_le_one).mp
    rw [← mulEquivHaarChar_trans,he,mulEquivHaarChar_refl,one_mul]
  have hm := mulEquivHaarChar_smul_map μ φ
  rw [hφ, one_smul] at hm
  have hp : MeasurePreserving φ μ μ := ⟨φ.continuous.measurable,hm⟩
  have hh : Inv.inv ∘ φ = ⇑t.toMeasurableEquiv := by funext x; exact inv_inv (t x)
  rw [← hh]
  exact (measurePreserving_inv μ).comp hp
end Measure

local notation "P" I => I → GeneralLinear r ℂ

def UnitaryGelfandStatement : Prop :=
  ∀ {I G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [IsInvInvariant μ]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (e : G ≃ₜ* (P I)) (π : G →* (H →L[ℂ] H)) (T : H →L[ℂ] H) (f : G → ℂ),
  (∀ k : G, (∀ i, e k i ∈ unitaryCompact ℂ r) → ∀ x, f (k*x) = f x ∧ f (x*k) = f x) →
  (∀ v, Integrable (fun x => f x • π x v) μ) →
  (∀ v, T v = ∫ x, f x • π x v ∂μ) → KPTraceSymmetricProducts π T

theorem unitaryGelfand : UnitaryGelfandStatement (r := r) := by
  intro I G H _ _ _ _ _ _ _ _ μ _ _ _ _ _ e π T f hf hi ht
  let K : Subgroup G := (Subgroup.pi Set.univ (fun _ : I => unitaryCompact ℂ r)).comap e.toMonoidHom
  have hc : Continuous (star : (P I) → (P I)) := by
    apply continuous_pi
    intro i
    rw [Units.continuous_iff]
    exact ⟨(Units.continuous_val.comp (continuous_apply i)).star,
      (Units.continuous_coe_inv.comp (continuous_apply i)).star⟩
  let σ : (P I) ≃ₜ (P I) := ⟨⟨star,star,star_star,star_star⟩,hc,hc⟩
  let t : G ≃ₜ G := (e.toHomeomorph.trans σ).trans e.symm.toHomeomorph
  have he (x : G) : e (t x) = star (e x) := e.apply_symm_apply _
  have ha (x y : G) : t (x*y) = t y * t x := by
    apply e.injective
    rw [he,map_mul,map_mul,he,he,star_mul]
  have hb : Function.Involutive t := fun x => e.injective (by rw [he,he,star_star])
  have : IsMulRightInvariant μ := by
    have h : IsMulRightInvariant μ.inv := inferInstance
    rwa [Measure.inv_eq_self] at h
  refine kpTraceGelfand μ π T f K t.toMeasurableEquiv (preserve μ t ha hb) ha ?_
    (fun k hk => hf k (fun i => hk i (Set.mem_univ _))) hi ht
  intro g
  choose k hk h using fun i => star_double (e g i)
  have hmem : e.symm k ∈ K := by
    change ∀ i ∈ Set.univ, e (e.symm k) i ∈ unitaryCompact ℂ r
    rw [e.apply_symm_apply]
    exact fun i _ => hk i
  refine ⟨_, hmem, _, hmem, e.injective ?_⟩
  change e (t g) = _
  rw [he, map_mul, map_mul, e.apply_symm_apply]
  exact funext h

end Langlands.KazhdanPatterson.KPArchRadial
