import Langlands.Endoscopy.Weighted.FacetChart
import Langlands.Endoscopy.Weighted.FacetVertex

/-! # Fixed positions in a facet and movement along a cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y r
variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

theorem OnGrid.add {e : ℕ} {a b : ℚ} (ha : OnGrid e a) (hb : OnGrid e b) :
    OnGrid e (a + b) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  exact ⟨m + n, by rw [add_mul, hm, hn, Int.cast_add]⟩

theorem OnGrid.sub {e : ℕ} {a b : ℚ} (ha : OnGrid e a) (hb : OnGrid e b) :
    OnGrid e (a - b) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  exact ⟨m - n, by rw [sub_mul, hm, hn, Int.cast_sub]⟩

theorem CutClosure.translate {e : ℕ} {a b c : ℚ} (h : CutClosure e a b) (hc : OnGrid e c) :
    CutClosure e (a + c) (b + c) := by
  intro z hz
  simpa only [sub_le_iff_le_add, le_sub_iff_add_le] using h (z - c) (hz.sub hc)

theorem Transport.Position.rootDepth_index {t : Transport R k} {v : ToralPoint D ℚ}
    (hv : t.Position v) (d : ℚ) (τ : TameOperator k) (a : R) :
    rootDepth v d (t.index τ a) = rootDepth v d a + t.shift τ a := by
  unfold rootDepth
  linarith [hv τ a]

/-- A fixed prime-integral position and a prime-integral depth. -/
def Transport.Admissible (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ) : Prop :=
  t.Position v ∧ TamePoint (ringChar k) v ∧ ¬ ringChar k ∣ d.den

/-- The affine shifts lie in the splitting grid and the character action has
finite image. No choice of representatives of the root multipliers is used. -/
def Transport.Grid (t : Transport R k) (e : ℕ) : Prop :=
  (∀ τ a, OnGrid e (t.shift τ a)) ∧
    ∃ H : Subgroup (D.X ≃ₗ[ℤ] D.X), (H : Set _) = Set.range t.weight ∧ Finite H

/-- An upper endpoint in the fixed apartment. The upper bound holds already
in the full split cell. Approximation takes place at admissible points. -/
def Transport.Upper (t : Transport R k) (e : ℕ) (v : ToralPoint D ℚ) (d : ℚ)
    (u : ToralPoint D ℚ) (s : ℚ) : Prop :=
  t.Admissible u s ∧ d ≤ s ∧ CellClosure (cuts R) e (v,d) (u,s) ∧
    (∀ w : ToralPoint D ℚ, ∀ b, CellClosure (cuts R) e (v,d) (w,b) → b ≤ s) ∧
    ∀ b : ℚ, b < s → ∃ (w : ToralPoint D ℚ) (a : ℚ),
      t.Admissible w a ∧ SameCell (cuts R) e (v,d) (w,a) ∧ b < a

/-- One grid for all positions and all descent actions with the same root
subset and the same splitting grid. -/
def FixedEndpointStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} (R : Set D.I) (e : ℕ), 0 < e →
    ∃ L : ℕ, 0 < L ∧ ∀ {k : Type r} [Field k] [Finite k] {N : ℕ},
      WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → ¬ ringChar k ∣ e →
      ∀ (t : Transport R k), t.Grid e → ∀ v d, t.Admissible v d →
        ∃ u s, t.Upper e v d u s ∧ OnGrid L s

/-- Cocharacter directions fixed on the relevant roots. -/
def Transport.Direction (t : Transport R k) (μ : D.X →ₗ[ℤ] ℤ) : Prop :=
  ∀ τ (a : R), μ (D.datum.root (t.index τ a)) = μ (D.datum.root a)

/-- Translation of the apartment position by `δ` times the cocharacter `μ`. -/
def step (v : ToralPoint D ℚ) (μ : D.X →ₗ[ℤ] ℤ) (δ : ℚ) : ToralPoint D ℚ :=
  v + δ • ((Algebra.linearMap ℤ ℚ).comp μ)

theorem step_apply (v : ToralPoint D ℚ) (μ : D.X →ₗ[ℤ] ℤ) (δ : ℚ) (χ : D.X) :
    step v μ δ χ = v χ + δ * μ χ := by simp [step]

theorem rootDepth_step (v : ToralPoint D ℚ) (d : ℚ) (μ : D.X →ₗ[ℤ] ℤ)
    (δ : ℚ) (a : R) : rootDepth (step v μ δ) (d + 2 * δ) a =
    rootDepth v d a + δ * (2 - μ (D.datum.root a)) := by
  rw [rootDepth, step_apply, rootDepth]
  ring

theorem Transport.Admissible.step [Finite k] {t : Transport R k} {v : ToralPoint D ℚ}
    {d δ : ℚ} {μ : D.X →ₗ[ℤ] ℤ} (h : t.Admissible v d) (hμ : t.Direction μ)
    (hδ : ¬ ringChar k ∣ δ.den) : t.Admissible (step v μ δ) (d + 2 * δ) := by
  have hp := CharP.prime_ringChar k
  refine ⟨?_, ?_, primeDen_add hp h.2.2 (primeDen_mul hp ?_ hδ)⟩
  · intro τ a
    rw [step_apply, step_apply, hμ τ a, add_right_comm, h.1 τ a]
  · intro χ
    rw [step_apply]
    exact primeDen_add hp (h.2.1 χ) (primeDen_mul hp hδ (by simpa using hp.not_dvd_one))
  · simpa using hp.not_dvd_one

/-- Arbitrarily small prime-integral moves with the old point in the closure
of the new cell. The depth increases at twice the speed of the parameter. -/
def NearbyStepStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    (t : Transport R k) (e : ℕ), 0 < e → ∀ v d, t.Admissible v d →
    ∀ μ, t.Direction μ → ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ δ < ε ∧
      ¬ ringChar k ∣ δ.den ∧ t.Admissible (step v μ δ) (d + 2 * δ) ∧
      CellClosure (cuts R) e (step v μ δ, d + 2 * δ) (v, d)

/-- The two geometric moves in the fixed apartment. -/
def FixedGeometryStatement : Prop :=
  FixedEndpointStatement.{i,x,y,r} ∧ NearbyStepStatement.{i,x,y,r}

end Langlands.Endoscopy.Weighted.Facet
