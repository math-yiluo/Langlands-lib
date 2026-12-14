import Langlands.Shimura.Unitary.HarrisClozelCompletionConvolution
import Langlands.Shimura.Unitary.HarrisClozelLevelPullback

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open NumberField Langlands.Global Langlands.GroupScheme Langlands.Hecke MeasureTheory
open Langlands.Global.AdelicFunctoriality Langlands.BaseChange Langlands.Correspondence
open Langlands.Unramified
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma LevelHecke CentralSimpleUnitaryData

section Local
attribute [local instance] heckeGeneralLinearTopology

variable {l : ℕ} [Fact l.Prime] (F : PadicField l) (r : ℕ)

theorem rationalStandardHecke_zero : rationalStandardHecke F r 0 = 1 := by
  apply Subtype.ext
  apply Finsupp.ext
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Rat.cast_injective (α := ℂ)
    change complexHeckeFunction (rationalStandardHecke F r 0) g =
      ((Finsupp.single ((1 : GeneralLinear (r + 1) F.Carrier) : _ ⧸ sphericalSubgroup F r)
        (1 : ℚ) (g : _ ⧸ sphericalSubgroup F r)) : ℂ)
    rw [rationalStandardHecke_apply, standardHeckeElement_apply, standardDiagonal_zero,
      TestFunction.doubleCosetSet_one, Set.indicator_apply, Finsupp.single_apply]
    simp only [apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero]
    exact if_congr (by rw [QuotientGroup.eq, inv_one, one_mul]; rfl) rfl rfl
end Local

variable {K : Type} [Field K] [NumberField K] {r p : ℕ} [Fact p.Prime]
local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove K P
local notation "F[" w "]" => CompletionPadic.padicField (K := K) (w : W).1
local notation "S[" w "]" => LevelHeckeAlgebra ℚ (sphericalSubgroup F[w] r)

/-- The factor characters of the linear spherical tests at one rational prime. -/
abbrev CompletionCharacters (K : Type) [Field K] [NumberField K] (r p : ℕ) [Fact p.Prime] :=
  ∀ w : FinitePlacesAbove K (rationalPrimePlace p),
    LevelHeckeAlgebra ℚ (sphericalSubgroup (CompletionPadic.padicField (K := K) w.1) r) →+* ℂ

variable (χ : CompletionCharacters K r p)

/-- Evaluate a tuple by multiplying the values of the individual characters. -/
def tupleCharacter : CompletionTests K r p →* ℂ where
  toFun φ := ∏ w : W, χ w (φ w)
  map_one' := Finset.prod_eq_one fun w _ => map_one (χ w)
  map_mul' φ ψ := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

theorem tupleCharacter_single (w : W) (a : S[w]) :
    tupleCharacter χ (Function.update 1 w a) = χ w a := by
  change (∏ v : W, χ v (Function.update (1 : CompletionTests K r p) w a v)) = _
  rw [Finset.prod_eq_single w]
  · rw [Function.update_self]
  · intro v _ hv
    rw [Function.update_of_ne hv, Pi.one_apply, map_one]
  · simp

variable (K r p) in
theorem tupleCharacter_injective : Function.Injective (tupleCharacter (K := K) (r := r) (p := p)) := by
  intro χ ψ h
  funext w
  apply RingHom.ext
  intro a
  rw [← tupleCharacter_single χ w a, ← tupleCharacter_single ψ w a, h]

theorem tupleCharacter_inv (hχ : ∀ (w : W) (a : S[w]),
    χ w (invertSpherical F[w] a) = starRingEnd ℂ (χ w a)) (φ : CompletionTests K r p) :
    tupleCharacter χ (invertCompletionTests φ) = starRingEnd ℂ (tupleCharacter χ φ) := by
  change (∏ w : W, χ w (invertSpherical F[w] (φ w))) = starRingEnd ℂ (∏ w : W, χ w (φ w))
  rw [map_prod]
  exact Finset.prod_congr rfl fun w _ => hχ w _

theorem tupleCharacter_standard (w : W) (i : Fin (r + 2)) :
    tupleCharacter χ (fun v => rationalStandardHecke F[v] r (if v = w then i else 0)) =
      χ w (rationalStandardHecke F[w] r i) := by
  change (∏ v : W, χ v (rationalStandardHecke F[v] r (if v = w then i else 0))) = _
  rw [Finset.prod_eq_single w]
  · rw [ite_eq_left rfl]
  · intro v _ hv
    rw [ite_eq_right hv, rationalStandardHecke_zero, map_one]
  · simp

theorem norm_tupleCharacter_le (φ : CompletionTests K r p) (C : W → ℝ)
    (h : ∀ w, ‖χ w (φ w)‖ ≤ C w) : ‖tupleCharacter χ φ‖ ≤ ∏ w : W, C w := by
  change ‖∏ w : W, χ w (φ w)‖ ≤ _
  rw [_root_.norm_prod]
  exact Finset.prod_le_prod₀ (fun w _ => norm_nonneg _) (fun w _ => h w)

variable {E A : Type} [Field E] [NumberField E] [IsTotallyReal E] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [DivisionRing A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A (r + 1)}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
  (B : UnitarySphericalBaseChange c) (m : Measure (UnitaryPoints p D)) [m.IsHaarMeasure]
  (ψ : HeckeAlgebra.Corner m (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c) →ₐ[ℂ] ℂ)

/-- Evaluate a tuple on the unitary side after spherical transfer of its external product. -/
def transferredTupleCharacter : CompletionTests K r p →* ℂ :=
  (transferCharacter c B m ψ).toMonoidHom.comp (completionProductHom K r p)

theorem transferredTupleCharacter_inv (hp : IsUnramifiedAt P K)
    (hψ : ∀ a, ψ (star a) = starRingEnd ℂ (ψ a)) (φ : CompletionTests K r p) :
    transferredTupleCharacter c B m ψ (invertCompletionTests φ) =
      starRingEnd ℂ (transferredTupleCharacter c B m ψ φ) := by
  change transferCharacter c B m ψ (completionProduct (invertCompletionTests φ)) = _
  rw [completionProduct_inv]
  exact transferCharacter_inv c hp B m ψ hψ _

omit [IsScalarTower E K A] in
theorem standard_value_of_tuple_eq (he : transferredTupleCharacter c B m ψ = tupleCharacter χ)
    (w : W) (i : Fin (r + 2)) :
    transferCharacter c B m ψ (completionStandard w i) = χ w (rationalStandardHecke F[w] r i) := by
  rw [← tupleCharacter_standard χ w i, ← he]
  rfl

end Langlands.Shimura.HarrisClozel
