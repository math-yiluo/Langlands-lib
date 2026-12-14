import Langlands.Shimura.PEL.HarrisKottwitzVirtualFrameFrobenius
import Langlands.AbelianScheme.LocalIsogenyRationalInverse
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalPolarizationLawsStatement

/-! # Polarization identities on the virtual isocrystal -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

namespace VirtualDatum
variable {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}} {k : Type} [Field k]
    {B : AbelianScheme (Spec (CommRingCat.of k))} {Y : DualWitness B} {Δ : VirtualDieudonne p k}
    (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)
    (lam : Hom0 B (Y.dual P))
local notation "W" => WittVector p k
local notation "QW" => FractionRing (WittVector p k)
local notation "M" => Δ.realization.obj (B.pDivisibleGroup p)
local notation "S" => (M).RationalSpace
local notation "E" => extendDualLift QW (weilDualLift (Δ := Δ) i)
local notation "T" => Δ.pull p k B B

/-- Alternation tested on functionals in the rational dual space. -/
def AlternatingFrame : Prop :=
  letI := Δ.charP
  letI := Δ.perfect
  ∀ l : Module.Dual QW S, l (frameOperator (Δ := Δ) i lam l) = 0

/-- An adjoint relation for the rational polarization holds on the lifted duals. -/
theorem frameOperator_adjoint (hi : IsWeilDual B Y Δ i) (a b : Hom0 B B)
    (h : comp0 _ _ _ a lam = comp0 _ _ _ lam (Y.rationalMap P Y b)) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ l : Module.Dual QW S, T a (frameOperator (Δ := Δ) i lam l) = frameOperator (Δ := Δ) i lam (l.comp (T b)) := by
  let := Δ.charP
  let := Δ.perfect
  intro l
  have he := congrArg (Δ.pull p k B (Y.dual P)) h
  rw [Δ.pull_comp, Δ.pull_comp] at he
  unfold frameOperator
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, weilDualLift_rational i hi]
  exact DFunLike.congr_fun he (E l)

/-- The pullback identity gives exactly the period factor of the form. -/
theorem frameOperator_similitude (hi : IsWeilDual B Y Δ i) (a : Hom0 B B) (q : ℚ)
    (h : Y.rationalPullback P Y a lam = q • lam) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ l : Module.Dual QW S, T a (frameOperator (Δ := Δ) i lam (l.comp (T a))) = (q : QW) • frameOperator (Δ := Δ) i lam l := by
  let := Δ.charP
  let := Δ.perfect
  intro l
  have he := congrArg (Δ.pull p k B (Y.dual P)) h
  rw [DualWitness.rationalPullback, Δ.pull_comp, Δ.pull_comp, Δ.pull_smul] at he
  unfold frameOperator
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, weilDualLift_rational i hi]
  exact DFunLike.congr_fun he (E l)

/-- The frame operator of a rational polarization is invertible. -/
theorem frameOperator_bijective (hlam : Y.IsRationalPolarization P lam) :
    letI := Δ.charP
    letI := Δ.perfect
    Function.Bijective (frameOperator (Δ := Δ) i lam) := by
  let := Δ.charP
  let := Δ.perfect
  let : CharZero QW := charZero_of_injective_ringHom (DieudonneModule.padicToWittFraction p k).injective
  obtain ⟨d, μ, hd, hμ, he⟩ := hlam
  let := hμ.1.isIso_rationalization_of_localRing
  have hbij : Function.Bijective (Δ.pull p k B (Y.dual P) (homToHom0 μ)) :=
    (Δ.realization.rationalIso (G := B.pDivisibleGroup p) (H := (Y.dual P).pDivisibleGroup p)
      ((rationalPDivisibleGroupFunctor (CommRingCat.of k) p).mapIso
        (asIso ((rationalization _).map μ)))).toLinearEquiv.bijective
  rw [he, Δ.pull_smul] at hbij
  have hdq : ((d : ℚ) : QW) ≠ 0 := by exact_mod_cast hd.ne'
  suffices hh : Function.Bijective (Δ.pull p k B (Y.dual P) lam) from hh.comp (E).bijective
  constructor
  · intro x y heq
    apply hbij.1
    exact congrArg (((d : ℚ) : QW) • ·) heq
  · intro y
    obtain ⟨x, hx⟩ := hbij.2 (((d : ℚ) : QW) • y)
    rw [LinearMap.smul_apply] at hx
    exact ⟨x, by simpa only [inv_smul_smul₀ hdq] using congrArg (fun z => ((d : ℚ) : QW)⁻¹ • z) hx⟩

/-- Integral alternating evaluation on a numerator suffices for the
rational operator, by clearing a denominator in the dual space. -/
theorem alternatingFrame_of_integral (d : ℕ) (μ : B ⟶ Y.dual P)
    (hd : 0 < d) (he : homToHom0 μ = (d : ℚ) • lam) :
    letI := Δ.charP
    letI := Δ.perfect
    (∀ l : Module.Dual W (M).X, l ((Δ.realization.mapHom _ _
      ((pDivisibleGroupFunctor (CommRingCat.of k) p).map μ)).val (weilDualLift i l)) = 0) →
    AlternatingFrame (Δ := Δ) i lam := by
  let := Δ.charP
  let := Δ.perfect
  let : CharZero QW := charZero_of_injective_ringHom (DieudonneModule.padicToWittFraction p k).injective
  intro h φ
  obtain ⟨a, l, hl⟩ := exists_scaled_dual QW φ
  have hm : Module.Dual.baseChange QW l (frameOperator (Δ := Δ) i (homToHom0 μ) (Module.Dual.baseChange QW l)) = 0 := by
    unfold frameOperator
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, extendDualLift_baseChange, Δ.pull_ofHom]
    change l ((Δ.realization.mapHom _ _ ((pDivisibleGroupFunctor (CommRingCat.of k) p).map μ)).val
      (weilDualLift (Δ := Δ) i l)) • (1 : QW) = 0
    rw [h, zero_smul]
  have hdq : ((d : ℚ) : QW) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hl, he, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right a.ne_zero,
    map_smul, smul_eq_mul, mul_eq_zero, or_iff_right a.ne_zero] at hm
  unfold frameOperator at hm ⊢
  rw [LinearMap.comp_apply, Δ.pull_smul, LinearMap.smul_apply, map_smul, smul_eq_mul] at hm
  exact (mul_eq_zero.mp hm).resolve_left hdq

end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
