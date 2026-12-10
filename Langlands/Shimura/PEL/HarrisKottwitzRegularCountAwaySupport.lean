import Langlands.Shimura.PEL.HarrisKottwitzRegularTriples
import Langlands.Shimura.Unitary.KottwitzSplitChartExtension
import Langlands.TraceFormula.TwistedOrbital

/-! # Away support and regularity of the rational entry of a Kottwitz triple -/

noncomputable section

open MeasureTheory NumberField
open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {q : ℕ} [Fact q.Prime]
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q) n)
  (w : FinitePlacesAbove K (rationalPrimePlace q))

local notation "σ" => D.rationalInvolution
local notation "F" => BaseField q
local notation "Fbar" => AlgebraicClosure F
local notation "G" => (σ).Points F

/-- The characteristic polynomial in a split chart is unchanged by geometric
conjugacy over the algebraic closure of the rational completion. -/
private theorem chartCharpoly_eq_of_geometricConj {x y : G}
    (h : IsConj ((σ).pointsMap (IsScalarTower.toAlgHom ℚ F Fbar) x)
      ((σ).pointsMap (IsScalarTower.toAlgHom ℚ F Fbar) y)) :
    (chartEquiv c.charts (x.1.1 : F ⊗[ℚ] A) w).charpoly =
      (chartEquiv c.charts (y.1.1 : F ⊗[ℚ] A) w).charpoly := by
  let e : w.1.adicCompletion K →ₐ[F] Fbar := IsAlgClosed.lift
  let ev : w.1.adicCompletion K ⊗[F] Fbar →ₐ[F] Fbar :=
    Algebra.TensorProduct.lift e (AlgHom.id F Fbar) (fun _ _ => Commute.all _ _)
  let proj : Fbar ⊗[ℚ] A →+* Matrix (Fin n) (Fin n) Fbar :=
    ev.toRingHom.mapMatrix.comp ((Pi.evalRingHom _ w).comp (extensionChart c Fbar).toRingHom)
  let coord : (σ).Points Fbar →* (Matrix (Fin n) (Fin n) Fbar)ˣ :=
    (Units.map proj.toMonoidHom).comp (((σ).baseChange Fbar).underlyingUnit)
  have heval (a : G) :
      (coord ((σ).pointsMap (IsScalarTower.toAlgHom ℚ F Fbar) a)).val =
        (chartEquiv c.charts (a.1.1 : F ⊗[ℚ] A) w).map e.toRingHom := by
    ext i j
    change ev (extensionChart c Fbar (AlgebraInvolution.changeCoefficients
      (IsScalarTower.toAlgHom ℚ F Fbar) (a.1.1 : F ⊗[ℚ] A)) w i j) = _
    rw [extensionChart_baseChange]
    simp [ev]
  obtain ⟨z, hz⟩ := isConj_iff.mp (coord.map_isConj h)
  have hpoly := congrArg (fun a : (Matrix (Fin n) (Fin n) Fbar)ˣ => a.val.charpoly) hz
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
    Matrix.charpoly_units_conj, heval, heval, Matrix.charpoly_map, Matrix.charpoly_map] at hpoly
  exact Polynomial.map_injective e.toRingHom e.injective hpoly

private theorem isRegularAtPlace_diagonal_iff (γ : (σ).similitudes) :
    IsRegularAtPlace c w ((σ).diagonalPoints F γ) ↔ IsRegularRational D γ := by
  let := D.finite
  let := D.central
  let := D.simple
  let a : A := (σ).underlyingUnit γ
  have hdim : reducedDegree K A = n := by
    change Nat.sqrt (Module.finrank K A) = n
    rw [D.dimension, pow_two, Nat.sqrt_eq]
  have heval : chartEquiv c.charts ((1 : F) ⊗ₜ[ℚ] a) w = c.charts w (1 ⊗ₜ[K] a) :=
    congrArg (c.charts w) ((PlaceTensor.placeTensorEquiv_tmul (rationalPrimePlace q) A
      (1 : F) a w).trans (by rw [map_one]))
  let e := (c.charts w).trans (Matrix.reindexAlgEquiv (w.1.adicCompletion K)
    (w.1.adicCompletion K) (finCongr hdim.symm))
  have hpoly : (reducedCharpoly K A a).map (algebraMap K (w.1.adicCompletion K)) =
      (c.charts w (1 ⊗ₜ[K] a)).charpoly := by
    rw [reducedCharpoly_map_chart K A e]
    exact Matrix.charpoly_reindex _ _
  change (chartEquiv c.charts ((1 : F) ⊗ₜ[ℚ] a) w).charpoly.Separable ↔
    (reducedCharpoly K A a).Separable
  rw [heval, ← hpoly, Polynomial.separable_map]

variable {p : ℕ} [Fact p.Prime] (hq : q ≠ p)

/-- A nonzero value of a regular-supported test at an away conjugate of a
matching entry forces the rational entry of the triple to be regular. -/
theorem KottwitzTriple.isRegularRational_of_away_conj_mem_support {L : Type}
    [Field L] [Algebra ℚ L] {t : KottwitzTriple D p L}
    (hm : t.HasMatchingAwayComponents) {f : (σ).PrimeToPoints p → ℂ}
    (hs : HasRegularAwaySupportAt D q hq c w f) (z : (σ).PrimeToPoints p)
    (hz : f (z⁻¹ * t.away * z) ≠ 0) : IsRegularRational D t.rational := by
  let v : PrimeToFinitePlace p := ⟨rationalPrimePlace q, by
    intro hp
    have hv := eq_rationalPrimePlace p hp
    exact hq (congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.symm.injective hv))⟩
  let localMap := DefiniteForms.primeToLocalMap σ p v
  let geom := (σ).pointsMap (IsScalarTower.toAlgHom ℚ F Fbar)
  have hlocal : IsRegularAtPlace c w (localMap (z⁻¹ * t.away * z)) := hs _ hz
  have hm' : IsConj (geom ((σ).diagonalPoints F t.rational)) (geom (localMap t.away)) := by
    exact hm v
  have hz' : IsConj (localMap t.away) (localMap (z⁻¹ * t.away * z)) :=
    localMap.map_isConj (isConj_iff.mpr ⟨z⁻¹, by rw [inv_inv]⟩)
  have hpoly := chartCharpoly_eq_of_geometricConj D c w (hm'.trans (geom.map_isConj hz'))
  apply (isRegularAtPlace_diagonal_iff D c w t.rational).mp
  unfold IsRegularAtPlace at hlocal ⊢
  rw [hpoly]
  exact hlocal

/-- A regularly supported away test has zero orbital integral on a matching
triple whose rational entry is nonregular. -/
def KottwitzTriple.NonregularAwayOrbitalVanishing
    {L : Type} [Field L] [Algebra ℚ L] (t : KottwitzTriple D p L)
    (f : (σ).PrimeToPoints p → ℂ)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) t.away))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) t.away))) : Prop :=
  t.HasMatchingAwayComponents → HasRegularAwaySupportAt D q hq c w f →
    ¬ IsRegularRational D t.rational → orbitalIntegral t.away ν f = 0

theorem KottwitzTriple.nonregularAwayOrbitalVanishing
    {L : Type} [Field L] [Algebra ℚ L] (t : KottwitzTriple D p L)
    (f : (σ).PrimeToPoints p → ℂ)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) t.away))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) t.away))) :
    KottwitzTriple.NonregularAwayOrbitalVanishing D c w hq t f ν := by
  intro hm hs hn
  have hz : twistedOrbitFunction (MonoidHom.id _) t.away f = 0 := by
    funext x
    induction x using Quotient.inductionOn with
    | h z =>
      change f (z⁻¹ * t.away * z) = 0
      by_contra ht
      exact hn (KottwitzTriple.isRegularRational_of_away_conj_mem_support D c w hq hm hs z ht)
  simp only [twistedOrbitalIntegral, hz, Pi.zero_apply, integral_zero]

end Langlands.Shimura.PEL.KottwitzPointCount
