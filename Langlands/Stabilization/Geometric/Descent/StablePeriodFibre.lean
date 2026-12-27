import Langlands.Stabilization.Geometric.Descent.StableClassFibre
import Langlands.Stabilization.Geometric.Descent.PeriodLift
import Langlands.Stabilization.Geometric.Descent.IndexedTransport
import Langlands.Stabilization.Geometric.RationalTorusFibreProof

/-! # Unfolding the stable central period over bounded classes -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.CentralPeriod

open Global GroupScheme

attribute [local instance] localTopology topology measurable normMeasurable

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {S : Finset (Place F)} {ζ : Z.Character}
    (P : CentralPeriod ζ S)

/-- Counting the image of the diagonal is the same as counting the rational units. -/
theorem diagonal_injective : Function.Injective P.diagonal := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  let := (Z.closed P.i).mono_overHom
  intro a b hab
  have he : Z.rationalAt S a.val = Z.rationalAt S b.val := congrArg Subtype.val hab
  have h := congrArg (Z.embedAt S (G.indices S P.i)) he
  rw [Z.embedAt_rationalAt, Z.embedAt_rationalAt] at h
  exact Subtype.ext ((cancel_mono (Z.embed P.i).hom.hom).mp
    (G.rationalAt_injective ⟨_, P.arch v⟩ P.i h))

variable {P} {m : P.Volume} (V : LiftVolume m)

/-- Periodization indexed by the rational units themselves. -/
theorem LiftVolume.units (f : normOne Z S → ℂ) (hf : Continuous f) (hk : HasCompactSupport f) :
    (∀ z : normOne Z S, Summable (fun w : P.units => f (P.diagonal w * z))) ∧
    m.Integrates (fun z => ∑' w : P.units, f (P.diagonal w * z)) (∫ z, f z ∂V.dz) := by
  obtain ⟨hs, hi⟩ := V.compatible f hf hk
  let e := (MonoidHom.ofInjective P.diagonal_injective).toEquiv
  exact ⟨fun z => e.summable_iff.mpr (hs z), hi.congr fun z =>
    (e.tsum_eq (fun w => f (w.val * z))).symm⟩

theorem Volume.Integrates.const_mul {f : normOne Z S → ℂ} {a : ℂ}
    (h : m.Integrates f a) (b : ℂ) : m.Integrates (fun z => b * f z) (b * a) := by
  obtain ⟨g, hg, hi, rfl⟩ := h
  exact ⟨fun t => b * g t, fun z => congrArg (b * ·) (hg z), hi.const_mul b, integral_const_mul _ _⟩

variable {Q : GroupScheme (Spec (CommRingCat.of F))} {q : (G.component P.i).G ⟶ Q}
    (h : CentralQuotient (Z.embed P.i) q) {x : (G.component P.i).points}

/-- A family of test values on the bounded classes. At a unit translate, its
value is the corresponding translate of the function for the original class.
Regularity and support are required only for that one weighted function. -/
structure StableIntegrand (P : CentralPeriod ζ S) {q : (G.component P.i).G ⟶ Q}
    (h : CentralQuotient (Z.embed P.i) q) {x : (G.component P.i).points}
    (hx : BoundedOutside S x) where
  value : h.boundedClasses S x → normOne Z S → ℂ
  translate : ∀ (w : P.units) (z : normOne Z S),
    value (h.unitClass P.arch P.good hx w) z =
      value (h.unitClass P.arch P.good hx 1) (P.diagonal w * z)
  continuous : Continuous (fun z => value (h.unitClass P.arch P.good hx 1) z * weight (ζ := ζ) z)
  compact : HasCompactSupport (fun z => value (h.unitClass P.arch P.good hx 1) z * weight (ζ := ζ) z)

namespace StableIntegrand

variable {h} {hx : BoundedOutside S x} (R : StableIntegrand P h hx)
    (hc : IsConnectedReductive (fullCentralizer h.source x).group)

def weighted (z : normOne Z S) : ℂ :=
  R.value (h.unitClass P.arch P.good hx 1) z * weight (ζ := ζ) z

theorem weighted_translate (w : P.units) (z : normOne Z S) :
    R.weighted (P.diagonal w * z) = R.value (h.unitClass P.arch P.good hx w) z * weight (ζ := ζ) z := by
  rw [weighted, R.translate w z, mul_comm (P.diagonal w), P.weight_unit]

include hc V in
/-- The series over the different bounded classes, with the character included. -/
theorem hasSum (z : normOne Z S) :
    HasSum (fun c => R.value c z * weight (ζ := ζ) z)
      ((Nat.card (StableComponents h.target (rationalPoints.map q x)) : ℂ)⁻¹ *
        ∑' w : P.units, R.weighted (P.diagonal w * z)) := by
  apply h.hasSum_boundedClasses P.arch P.good hx hc
  exact ((V.units R.weighted R.continuous R.compact).1 z).hasSum.congr_fun
    (fun w => (R.weighted_translate w z).symm)

include hc in
/-- The group of rational points of the quotient component scheme occurs in
the denominator after integration on the central period. -/
theorem integrates : m.Integrates
    (fun z => (∑' c, R.value c z) * weight (ζ := ζ) z)
    ((Nat.card (StableComponents h.target (rationalPoints.map q x)) : ℂ)⁻¹ *
      ∫ z, R.weighted z ∂V.dz) := by
  apply ((V.units R.weighted R.continuous R.compact).2.const_mul _).congr
  intro z
  rw [← tsum_mul_right]
  exact (R.hasSum V hc z).tsum_eq.symm

include hc in
/-- A finite expansion at the original class can be integrated termwise
after unfolding the full series. The individual terms need not descend
under the diagonal action. -/
theorem integrates_expansion {I : Type*} (a : Finset I) (b : I → ℂ)
    (u : I → normOne Z S → ℂ)
    (he : ∀ z, R.weighted z = ∑ j ∈ a, b j * u j z)
    (hi : ∀ j ∈ a, Integrable (u j) V.dz) :
    m.Integrates (fun z => (∑' c, R.value c z) * weight (ζ := ζ) z)
      ((Nat.card (StableComponents h.target (rationalPoints.map q x)) : ℂ)⁻¹ *
        ∑ j ∈ a, b j * ∫ z, u j z ∂V.dz) := by
  have hr := R.integrates V hc
  have eq : (∫ z, R.weighted z ∂V.dz) = ∑ j ∈ a, b j * ∫ z, u j z ∂V.dz := by
    rw [show R.weighted = _ from funext he, integral_finsetSum _ (fun j hj =>
      (hi j hj).const_mul (b j))]
    simp only [integral_const_mul]
  rwa [eq] at hr

end StableIntegrand
end Langlands.Stabilization.Geometric.Descent.CentralPeriod
