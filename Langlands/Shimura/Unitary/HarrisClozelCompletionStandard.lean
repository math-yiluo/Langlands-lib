import Langlands.Shimura.Unitary.HarrisClozelCompletionProduct
import Langlands.Shimura.Unitary.HarrisClozelRationalLevelTests

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open NumberField Langlands.Global Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality Langlands.BaseChange Langlands.Correspondence
open Langlands.Unramified
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Shimura.UnitaryFundamentalLemma
open KottwitzUnramified KottwitzLocal SatakeAlgebra LevelHecke CentralSimpleUnitaryData
open HarrisClozel Hecke.TestFunction MeasureTheory

section Local

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField p) (r : ℕ) (i : Fin (r + 2))

private theorem standard_isRational : IsRationalLevelTest (sphericalSubgroup F r)
    (fun g => standardHeckeElement F r i g) := by
  let J := sphericalOpenSubgroup F r
  let a := standardDiagonal F r i
  have hm := doubleCosetIndicator_mem J (sphericalOpenSubgroup_isCompact F r) a
  simp only [standardHeckeElement_apply]
  constructor
  · exact HasCompactSupport.intro (isCompact_doubleCosetSet J (sphericalOpenSubgroup_isCompact F r) a)
      (fun _ hx => Set.indicator_of_notMem hx _)
  · intro g
    rw [Set.indicator_apply]
    split
    · exact ⟨1, Rat.cast_one⟩
    · exact ⟨0, Rat.cast_zero⟩
  · exact fun k hk x => hm.1 ⟨k, hk⟩ x
  · exact fun k hk x => hm.2 ⟨k, hk⟩ x

/-- The rational level Hecke element of the standard diagonal double coset. -/
def rationalStandardHecke : LevelHeckeAlgebra ℚ (sphericalSubgroup F r) :=
  ((standard_isRational F r i).exists_hecke (sphericalOpenSubgroup F r).isOpen).choose

theorem rationalStandardHecke_apply (g : GeneralLinear (r + 1) F.Carrier) :
    complexHeckeFunction (rationalStandardHecke F r i) g = standardHeckeElement F r i g :=
  congrFun ((standard_isRational F r i).exists_hecke (sphericalOpenSubgroup F r).isOpen).choose_spec g

theorem rationalStandardHecke_sum (z : Fin (r + 1) → ℂˣ) :
    (heckeFun (rationalStandardHecke F r i)).sum
      (fun q x => (x : ℂ) * sphericalPrincipalSeriesSection F z q.out) =
        standardHeckeScalar F (Eigenvalues.ofTuple z) i := by
  obtain ⟨ω, hω⟩ := (satakeCharacter p F r).1 (Eigenvalues.ofTuple z)
  rw [← hω i, satakeCharacter_eq_integral_sphericalPrincipalSeriesSection F z ω hω]
  simp_rw [← rationalStandardHecke_apply]
  exact (integral_cosetFunction_mul (sphericalOpenSubgroup F r).isOpen _ (sphericalHaar_self F r)
    (heckeFun (rationalStandardHecke F r i)) (sphericalPrincipalSeriesSection F z)
    (fun g k hk => sphericalPrincipalSeriesSection_rightInvariant F z g ⟨k, hk⟩)).symm

end Local


variable {K : Type} [Field K] [NumberField K] {r p : ℕ} [Fact p.Prime]
local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove K P
local notation "J" => linearLevel K (r + 1) p
local notation "F[" w "]" => CompletionPadic.padicField (K := K) (w : W).1

/-- Vary the standard double coset at just one completion above the rational prime. -/
def completionStandard (w : W) (i : Fin (r + 2)) : LevelHeckeAlgebra ℚ J :=
  completionProduct (K := K) (p := p) (r := r)
    (fun u => rationalStandardHecke F[u] r (if u = w then i else 0))

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {A : Type} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A (r + 1)}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))

theorem completionStandard_act (w : W) (i : Fin (r + 2)) (B : UnitarySphericalBaseChange c)
    (ξ : unitaryTorus c →* ℂˣ) (hξ : IsUnitaryUnramifiedCharacter c ξ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ (UnitaryPoints p D) V}
    (hτ : KottwitzUnramified.IsSubquotientOf (unitaryPrincipalSeries c ξ).representation τ)
    (v : fixedVectors τ (unitaryLevel c)) (hunr : IsUnramifiedAt P K) :
    (changeCoefficientRing (unitaryLevel c) (algebraMap ℚ ℂ) (B.hom (completionStandard w i))) • v =
      standardHeckeScalar F[w] (unitaryBaseChangeEigenvalues c ξ w) i • v := by
  unfold completionStandard
  rw [completionProduct_act _ c B ξ hξ hτ v hunr]
  rw [Finset.prod_eq_single w]
  · rw [ite_eq_left rfl, rationalStandardHecke_sum F[w] r i]
    rfl
  · intro u _ hu
    rw [ite_eq_right hu, rationalStandardHecke_sum F[u] r 0, standardHeckeScalar_zero]
  · simp

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (τ : Representation ℂ (UnitaryPoints p D) V)

/-- At each completion the standard operators on the linear side and their transfers
on the unitary side have common scalars on their respective fixed spaces. -/
def HasCommonStandardScalars (B : UnitarySphericalBaseChange c)
    (π : ∀ w : W, Langlands.Automorphic.LocalRealization K (r + 1) w.1) : Prop :=
  ∀ (w : W) (i : Fin (r + 2)), ∃ a : ℂ,
    (∀ v : fixedVectors τ (unitaryLevel c),
      (changeCoefficientRing (unitaryLevel c) (algebraMap ℚ ℂ) (B.hom (completionStandard w i))) • v =
        a • v) ∧
    ∀ f : (π w).SphericalVectors, (π w).standardHeckeOperator i f = a • f

private theorem eq_of_smul_fixed {S : Submodule ℂ V} (h : S ≠ ⊥) {a b : ℂ}
    (he : ∀ v : S, a • v = b • v) : a = b := by
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr h
  obtain ⟨v, hne⟩ := exists_ne (0 : S)
  exact smul_left_injective ℂ hne (he v)

set_option maxHeartbeats 4000000 in
theorem isUnramifiedBaseChange_iff_common (B : UnitarySphericalBaseChange c)
    (π : ∀ w : W, Langlands.Automorphic.LocalRealization K (r + 1) w.1)
    (hunr : IsUnramifiedAt P K) (hirr : τ.IsIrreducible) (hadm : IsAdmissible τ) :
    IsUnramifiedBaseChange c τ π ↔
      fixedVectors τ (unitaryLevel c) ≠ ⊥ ∧ (∀ w, (π w).SphericalVectors ≠ ⊥) ∧
        HasCommonStandardScalars c τ B π := by
  constructor
  · rintro ⟨hv, ξ, hξ, hτ, hπ⟩
    refine ⟨hv, fun w => (hπ w).1, fun w i => ⟨_, ?_, (hπ w).2 i⟩⟩
    exact fun v => completionStandard_act c w i B ξ hξ hτ v hunr
  · rintro ⟨hv, hπ, hs⟩
    obtain ⟨ξ, hξ, hτ⟩ := exists_unitaryPrincipalSeries c hunr τ hirr hadm hv
    refine ⟨hv, ξ, hξ, hτ, fun w => ⟨hπ w, fun i => ?_⟩⟩
    obtain ⟨a, ha, ha'⟩ := hs w i
    have he := eq_of_smul_fixed hv (a := a)
      (b := standardHeckeScalar F[w] (unitaryBaseChangeEigenvalues c ξ w) i)
      (fun v => (ha v).symm.trans (completionStandard_act c w i B ξ hξ hτ v hunr))
    subst a
    exact ha'

end Langlands.Shimura.UnitaryFundamentalLemma
