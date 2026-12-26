import Langlands.Endoscopy.Weighted.DiagonalOrders
import Langlands.Endoscopy.Weighted.TameQuotientJet

/-! # Integral parameters from auxiliary evaluations of basic invariants -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open Nonstandard Ngo InvariantCoordinates MvPolynomial LocalField
open scoped ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {Δ Γ : Type*} [Group Δ] [Finite Δ] [Group Γ]
    {D : BasedDatum} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
    (E : RootInduction ρ σ S M) (δ : UnramifiedQuotient K Δ) (f : Δ →* Γ)
    {k : Type*} [Field k] [Algebra k (SeparableClosure K)]
    (T : ToralGenerators k E.endoscopicDatum) (R : TameResultant k D.datum E.endoscopicDatum)

local notation "Ω" => SeparableClosure K
local notation "ν" => algebraicExtensionAddValuation K (SeparableClosure K)

/-- An integral evaluation on the quotient for the pulled back action, with
at most simple contact with the reduced discriminant. -/
structure SimpleEvaluation where
  v : Fin (Module.finrank ℤ D.X) → Ω
  integral (i) : 0 ≤ ν (v i)
  rational : RationalQuotient δ (E.endoscopicAction.comp f) (point T v)
  simple : ν (aeval v (E.reducedDiscriminant T R)) ≤ 1

namespace SimpleEvaluation
variable {E δ f T R} (a : E.SimpleEvaluation δ f T R)

theorem reduced_ne_zero : aeval a.v (E.reducedDiscriminant T R) ≠ 0 := by
  intro h
  have hs := a.simple
  rw [h, AddValuation.map_zero] at hs
  exact (not_le.mpr (WithTop.coe_lt_top (1 : ℝ))) hs

theorem discriminant_ne_zero : point T a.v (rootDiscriminant k E.endoscopicDatum) ≠ 0 := by
  have h := a.reduced_ne_zero
  rw [reducedDiscriminant, map_mul] at h
  exact left_ne_zero_of_mul h

theorem regular {Z : ToralPoint D Ω} (hz : E.endoscopicChart.point k Z = point T a.v) :
    ToralRegular Z := by
  let := Fintype.ofFinite D.I
  have h := (E.aeval_reducedDiscriminant_ne_zero_iff T R a.v).mp a.reduced_ne_zero
  rw [E.aeval_ambientDiscriminant T hz] at h
  exact fun i => Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)

variable [Finite k]

/-- The zero-depth invariant jet at the origin detects integrality. -/
theorem lift_integral {Z : ToralPoint D Ω} (hz : E.endoscopicChart.point k Z = point T a.v) :
    ∀ χ, 0 ≤ ν (Z χ) := by
  have h0 : ∀ χ, 0 ≤ ν ((0 : ToralPoint D Ω) χ) := by simp
  have hj : LeviInvariantJet k S ν 0 (0 : ToralPoint D Ω) Z := by
    rw [E.endoscopicChart.jet_iff, hz]
    apply JetValues.of_polynomial (by simp) T.equiv (fun _ => E.endoscopicChart.integral k h0 _)
    intro i
    rw [point_generator, Nat.cast_zero, WithTop.coe_zero]
    exact (ν).map_le_sub (E.endoscopicChart.integral k h0 _) (a.integral i)
  rw [← toralValue_integral_iff (k := k) (S := S)]
  exact (InvariantJet.integral_iff hj (by simp)).mp
    ((toralValue_integral_iff (k := k) (S := S)).mpr h0)

variable [Algebra k K] [IsScalarTower k K (SeparableClosure K)]
    (hw : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure K))

include hw in
theorem existsUnique : ∃! b : RegularParameter δ (ρ.comp f) S,
    E.endoscopicChart.Represents (point T a.v) b ∧ b.Integral := by
  have hf := E.endoscopicChart.regularFibres_of_unit k hw
  obtain ⟨Z, hz⟩ := (hf _ a.discriminant_ne_zero).1
  have hc : E.endoscopicChart.MatchesAction (ρ.comp f) (E.endoscopicAction.comp f) :=
    fun τ => E.endoscopic_matches (f τ)
  let b : RegularParameter δ (ρ.comp f) S :=
    ⟨toralOrbit S Z, ⟨Z, rfl, a.regular hz⟩,
      LeviQuotientChart.fixed_of_regularFibres hf hc a.rational a.discriminant_ne_zero hz⟩
  have hr : E.endoscopicChart.Represents (point T a.v) b :=
    fun Y hy => (E.endoscopicChart.point_eq k hy).trans hz
  exact ⟨b, ⟨hr, Z, rfl, a.lift_integral hz⟩,
    fun _ h => LeviQuotientChart.Represents.unique hf a.discriminant_ne_zero h.1 hr⟩

/-- The unique integral regular parameter of the evaluation. -/
def parameter : RegularParameter δ (ρ.comp f) S := (a.existsUnique hw).exists.choose

theorem represents : E.endoscopicChart.Represents (point T a.v) (a.parameter hw) :=
  (a.existsUnique hw).exists.choose_spec.1

theorem parameter_integral : (a.parameter hw).Integral := (a.existsUnique hw).exists.choose_spec.2

theorem eq_parameter {b : RegularParameter δ (ρ.comp f) S}
    (hb : E.endoscopicChart.Represents (point T a.v) b) : b = a.parameter hw :=
  LeviQuotientChart.Represents.unique (E.endoscopicChart.regularFibres_of_unit k hw)
    a.discriminant_ne_zero hb (a.represents hw)

end SimpleEvaluation
end Langlands.Endoscopy.Weighted.RootInduction
