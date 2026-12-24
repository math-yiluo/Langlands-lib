import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Langlands.Stabilization.Local.SL2Shell
import Langlands.Stabilization.Local.EpsilonMap
import Langlands.Stabilization.Local.EndoscopicIntegral

/-! # The split torus and the spherical test line for SL₂ over ℚ₃ -/

noncomputable section
open MeasureTheory Topology Classical
namespace Langlands.Stabilization.Local.SL2Check
open HarmonicAnalysis Endoscopy.EllipticSL2 Endoscopy.SimultaneousTransfer
open Endoscopy.Weighted.OrbitalGerm
attribute [local instance] intsMeasurable intsBorel

abbrev T := ℚ_[3]ˣ

def difference (u : T) : ℚ_[3] := (u : ℚ_[3]) - ↑u⁻¹

abbrev Regular := {u : T // difference u ≠ 0}

def point : Regular := ⟨t, by
  change (2 : ℚ_[3]) - (2 : ℚ_[3])⁻¹ ≠ 0
  norm_num⟩

/-- Signed height in lattice units, positive in the upper chamber. -/
def degree (u : T) : ℤ := -(u : ℚ_[3]).valuation

def torusHeight : HeightChart T ℤ where
  linear := {
    toFun := fun x => degree x.toMul
    map_zero' := by change -(1 : ℚ_[3]).valuation = 0; simp
    map_add' := by
      intro a b
      change -((a.toMul : ℚ_[3]) * (b.toMul : ℚ_[3])).valuation = _
      rw [Padic.valuation_mul a.toMul.ne_zero b.toMul.ne_zero, neg_add]
      rfl }
  origin := 0
  loc := by
    intro s
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    change degree a ∈ s at ha
    have hc : Continuous (fun b : T => ‖(b : ℚ_[3]) - (a : ℚ_[3])‖) := by fun_prop
    have hp : ‖(a : ℚ_[3]) - (a : ℚ_[3])‖ < ‖(a : ℚ_[3])‖ := by simp [a.ne_zero]
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hp] with b hb
    change degree b ∈ s
    have h := Padic.norm_eq_of_norm_sub_lt_right hb
    rw [Padic.norm_eq_zpow_neg_valuation b.ne_zero, Padic.norm_eq_zpow_neg_valuation a.ne_zero,
      zpow_right_inj₀ (by norm_num) (by norm_num)] at h
    exact (show degree b = degree a from h).symm ▸ ha

def frame : HaarFrame where
  Line := ℂ
  coord := LinearEquiv.refl ℂ ℂ

/-- Ordinary orbital integrals on the torus are point evaluations. -/
abbrev torus : LeviChart where
  G := T
  td := ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn
    Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  A := ℤ
  height := torusHeight
  Index := T
  orb := {
    haar := frame
    ht := degree
    value := fun u => (LinearMap.proj u).comp (schwartzBruhatSubmodule T).subtype
    atHeight := by intro i b f; change b (0 + degree i) * f i = _; rw [zero_add]; rfl }

def orbitPoint (u : Regular) (y : ℚ_[3]) : G :=
  let n := upper (y / difference u.val)
  n⁻¹ * splitRep u.val * n

/-- The normalized unweighted integral on the spherical unit. -/
def volumeAt (u : Regular) : ℂ := ∫ y : ℤ_[3], spherical (orbitPoint u y) ∂dy

/-- On the spherical test line the scalar `c` denotes `c • spherical`. -/
abbrev source : Tests where
  Test := ℂ
  haar := frame
  Index := Regular
  orbital u := (volumeAt u) • LinearMap.id

/-- Actual split regular orbital distributions on the diagonal torus. -/
def delta (u : Regular) : Dist torus.orb.compact := torus.orb.compact.eval u.val

/-- Extend a row from the span of regular point masses to the algebraic dual. -/
def fromValues (v : Regular → ℂ) : Dist torus.orb.compact →ₗ[ℂ] Dist source :=
  ((Finsupp.linearCombination ℂ v).comp
    (Finsupp.linearCombination ℂ delta).leftInverse).smulRight (source.eval point)

def ChartStatement : Prop := ShellStatement →
  degree t = 0 ∧ volumeAt point = 1 ∧
  (∀ c : ℂ, ∃ f : SchwartzBruhat G, ∀ g, f g = c * spherical g) ∧
  Function.Injective source.classOf ∧ LinearIndependent ℂ delta ∧
  ∀ (v : Regular → ℂ) (u : Regular) (c : ℂ),
    fromValues v (delta u) (source.classOf c) = c * v u

end Langlands.Stabilization.Local.SL2Check
