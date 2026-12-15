import Langlands.Covering.KazhdanPatterson.KPTracePlace
import Langlands.Covering.KazhdanPatterson.KPTraceScalarRestriction

/-! # Scalar power projection of summable product comparisons -/

noncomputable section
namespace Langlands.KazhdanPatterson.KPTracePlace
open MeasureTheory HarmonicAnalysis JacquetLanglands TraceFormula
open Hecke.TestFunction
open GeneralLinear (scalar)
open private trace_prod_update from Langlands.Covering.KazhdanPatterson.KPTraceSlice
attribute [local instance] trivialCoefficientAction

variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)

def Z (z : p.Fˣ) : Subgroup.center p.E :=
  ⟨_, scalarPowerLift_mem_center p.G n (fun a => Subtype.ext a.property) z⟩

def Compatible (a : p.Term) : Prop := ∀ z, a.χ.character (p.Z z) = p.ω z

theorem norm_scalar (z : p.Fˣ) : ‖(p.ω z : ℂ)‖ = 1 := by
  let := centralQuotientMeasurableSpace p.F (r+1)
  have := centralQuotientBorelSpace p.F (r+1)
  obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_centralQuotient p.F (r+1)
  obtain ⟨χ, _⟩ := (p.hs μ).2
  have := (Representation.irreducible_iff_isSimpleModule_asModule p.π.representation).mp p.hi
  have : Nontrivial p.π := IsSimpleModule.nontrivial (MonoidAlgebra ℂ p.Lin) p.π.representation.asModule
  obtain ⟨x,hx⟩ := exists_ne (0 : p.π)
  let t := splitScalarCenter (F := p.F) (Nat.succ_pos r) z
  have he : (p.ω z : ℂ) = χ.character t := smul_left_injective ℂ hx
    ((p.hact z x).symm.trans (χ.acts t x))
  rw [he, χ.norm_eq_one]

abbrev Pair := {x : p.Test // p.Matches x}

set_option maxHeartbeats 900000 in
theorem shift (z : p.Fˣ) (x : p.Pair) : ∃ y : p.Pair,
    p.linear y.val = (p.ω z : ℂ) * p.linear x.val ∧ ∀ a : p.Term,
    p.cover a y.val = (a.χ.character (p.Z z) : ℂ) * p.cover a x.val := by
  let y : p.Test := (leftTranslate (scalar z) x.val.1, leftTranslate (p.Z z).val x.val.2)
  have hy : p.Matches y := by
    intro ω ho χ hε hχ t ht ν hr hv
    have hl : glCentralAverage p.μZ ω y.1 = fun g => (ω z : ℂ) * glCentralAverage p.μZ ω x.val.1 g := by
      funext g
      unfold glCentralAverage
      rw [← integral_mul_left_eq_self (μ := p.μZ) (fun u => y.1 (scalar u * g) * (ω u : ℂ)) z,
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      change x.val.1 ((scalar z)⁻¹ * (scalar (z * u) * g)) * (ω (z * u) : ℂ) = _
      rw [map_mul, mul_assoc, inv_mul_cancel_left, map_mul, Units.val_mul]
      ring
    have hc : centerAverage p.νZ χ y.2 = fun g => (ω z : ℂ) * centerAverage p.νZ χ x.val.2 g := by
      funext g
      unfold centerAverage
      rw [← integral_mul_left_eq_self (μ := p.νZ) (fun u : Subgroup.center p.E =>
        y.2 (u.val * g) * (χ u : ℂ)) (p.Z z), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      change x.val.2 ((p.Z z).val⁻¹ * (↑(p.Z z * u) * g)) * (χ (p.Z z * u) : ℂ) = _
      rw [Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left, map_mul, Units.val_mul,
        show χ (p.Z z) = ω z from hχ z (p.Z z).property]
      ring
    have hh := x.property ω ho χ hε hχ t ht ν hr hv
    rw [hl, hc]
    have hh' (q) : twistedOrbitFunction (MonoidHom.id p.Lin) t
        (fun g => (ω z : ℂ) * glCentralAverage p.μZ ω x.val.1 g) q =
        (ω z : ℂ) * twistedOrbitFunction (MonoidHom.id p.Lin) t (glCentralAverage p.μZ ω x.val.1) q := by
      induction q using Quotient.inductionOn with | _ => rfl
    unfold coverOrbitalIntegral orbitalIntegral twistedOrbitalIntegral at hh ⊢
    simp_rw [hh']
    rw [integral_const_mul, integral_const_mul, mul_left_comm, hh, mul_left_comm]
  refine ⟨⟨y, hy⟩, ?_, ?_⟩
  · dsimp only [linear, y]
    rw [BaseChange.distribution_leftTranslate_of_scalar p.μ p.π.representation p.hs.isAdmissible
      _ _ (p.hact z), mul_left_comm]
  · intro a
    exact BaseChange.distribution_leftTranslate_of_scalar p.ν _ a.ha _ _ (a.χ.acts _) _

/-- A summable product comparison can be restricted simultaneously at every place. -/
def ScalarProjectionStatement : Prop :=
  ∀ {r n : ℕ} [NeZero n] {c : ℤ} {V ι : Type} [Fintype V] (P : V → KPTracePlace r n c)
    (a : ι → ∀ v, (P v).Term), Comparison P a →
    ∃ s : Set ι, (∀ i ∈ s, ∀ v, (P v).Compatible (a i v)) ∧ Comparison P (fun i : s => a i.val)

set_option maxHeartbeats 1000000 in
theorem scalarProjection : ScalarProjectionStatement := by
  classical
  intro r n _ c V ι _ P a h
  let X := ℂ × (∀ v, (P v).Pair)
  let L := fun x : X => x.1 * ∏ v, (P v).linear (x.2 v).val
  let R := fun x : X => fun i => x.1 * ∏ v, (P v).cover (a i v) (x.2 v).val
  let J := Σ v, (P v).Fˣ
  let phase := fun z : J => fun i => ((P z.1).ω z.2 : ℂ)⁻¹ *
    ((a i z.1).χ.character ((P z.1).Z z.2) : ℂ)
  have hn (z : J) (i : ι) : ‖phase z i‖ = 1 := by
    simp only [phase, norm_mul, norm_inv, norm_scalar, UnitaryCentralCharacter.norm_eq_one,
      inv_one, one_mul]
  have hs (x : X) : HasSum (R x) (L x) :=
    (h (fun v => (x.2 v).val) (fun v => (x.2 v).property)).mul_left x.1
  have ht (z : J) (x : X) : ∃ y, L y = L x ∧ ∀ i, R y i = phase z i * R x i := by
    obtain ⟨w, z⟩ := z
    obtain ⟨y, hl, hc⟩ := (P w).shift z (x.2 w)
    refine ⟨(x.1 * ((P w).ω z : ℂ)⁻¹, Function.update x.2 w y), ?_, fun i => ?_⟩
    · dsimp only [L]
      rw [trace_prod_update (fun v (t : (P v).Pair) => (P v).linear t.val) w x.2 y, hl,
        ← Finset.mul_prod_erase Finset.univ (fun v => (P v).linear (x.2 v).val) (Finset.mem_univ w)]
      field_simp
    · dsimp only [R, phase]
      rw [trace_prod_update (fun v (t : (P v).Pair) => (P v).cover (a i v) t.val) w x.2 y, hc,
        ← Finset.mul_prod_erase Finset.univ (fun v => (P v).cover (a i v) (x.2 v).val) (Finset.mem_univ w)]
      ring
  let s := {i : ι | ∀ z : J, phase z i = 1}
  refine ⟨s, ?_, ?_⟩
  · intro i hi v z
    apply Units.ext
    exact ((inv_mul_eq_one₀ ((P v).ω z).ne_zero).mp (hi ⟨v,z⟩)).symm
  · intro f hf
    let x : X := (1, fun v => ⟨f v, hf v⟩)
    have he : L x = ∑' i : s, R x i.val := kpTraceCharacterProjection L R phase hn ht
      (fun t => (hs t).summable) (fun t => (hs t).tsum_eq.symm) x
    have he' : HasSum (fun i : s => R x i.val) (L x) := he.symm ▸
      ((hs x).summable.subtype (· ∈ s)).hasSum
    simpa only [x, R, L, one_mul] using he'

end Langlands.KazhdanPatterson.KPTracePlace
