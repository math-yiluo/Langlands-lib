import Langlands.Shimura.PEL.HarrisEllipticCharacterNormalization
import Langlands.Shimura.PEL.HarrisRankTwoCharacterRestriction
import Langlands.Shimura.PEL.HarrisSplitCoefficientWeylTrace

/-! # The Weyl-alternant reduction of the regular elliptic Harris character sum -/

noncomputable section

open Algebra NumberField Module CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinearProduct Langlands.Archimedean
open Langlands.Archimedean.HarishChandraPair
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

section WeylQuotients

variable {I : Type u} [Fintype I] {n : ℕ} (d : I) (hn : 0 < n)

local notation "W" => (I → Equiv.Perm (Fin n))
local notation "ε" => (-1 : ℂ) ^ (n - 1)

/-- The signed signature-subgroup alternant for an inverse character and a
chosen Weyl parameter. -/
def harrisInverseWeylQuotient (f : (I → Fin n → ℂ) → ℂ) (e : W)
    (x : I → Fin n → ℂ) : ℂ :=
  ε * harrisWeylSign ℂ e *
    (harrisSignatureWeylAlternant d hn
      (fun y => f (fun τ j => y τ ((e τ).symm j))) x / harrisWeylDenominator x)

private theorem sum_harrisInverseWeylQuotient
    (f : (I → Fin n → ℂ) → ℂ) (e : W) (x : I → Fin n → ℂ) :
    (∑ i, harrisInverseWeylQuotient d hn f e
      (fun τ j => x τ (harrisWeylTransposition d hn i τ j))) =
        ε * (harrisFullWeylAlternant f x / harrisWeylDenominator x) := by
  simp_rw [harrisInverseWeylQuotient]
  rw [← Finset.mul_sum, harrisEllipticWeylQuotientSum d hn (K := ℂ),
    harrisFullWeylAlternant_pullback, mul_div_assoc]
  calc
    _ = ε * ((harrisWeylSign ℂ e * harrisWeylSign ℂ e) *
        (harrisFullWeylAlternant f x / harrisWeylDenominator x)) := by ac_rfl
    _ = _ := by rw [harrisWeylSign_mul_self, one_mul]

end WeylQuotients

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {V₀ : Type a} [AddCommGroup V₀] [Module L V₀]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation V₀)
  [FiniteDimensional L V₀]

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "H" => ↥(multiplier σ).ker
local notation "I" => (E →+* ℝ)
local notation "J" => Fin (Nat.card I)
local notation "T" => diagonalFactorTorus n J (CommRingCat.of ℂ)
local notation "Pdiag" => diagonalRootDatum n J ℂ
local notation "W" => (I → Equiv.Perm (Fin n))
local notation "ε" => (-1 : ℂ) ^ (n - 1)
local notation "hn" => Nat.zero_lt_of_lt D.rank_gt_one

private local instance : MeasurableSpace (multiplier D.rationalInvolution).ker := borel _
private local instance : BorelSpace (multiplier D.rationalInvolution).ker := ⟨rfl⟩

/-- The matrix part of the shifted highest-weight monomial in real-place order. -/
def harrisShiftedCoefficientMonomial [Fintype (E →+* ℝ)] (place : I ≃ J)
    (lam : characterLattice T) (x : I → Fin n → ℂ) : ℂ :=
  let wt := splitTorus.characterLatticeEquiv ℂ (Option (J × Fin n))
    (lam + diagonalWeylShift n J ℂ)
  ∏ τ, ∏ j, x τ j ^ wt (some (place τ, j))

/-- The connected discrete-series input on the multiplier-one group. It
matches the inverse of the actual summand trace character with the shifted
coefficient weight on the regular diagonal torus. -/
def HarrisMultiplierOneWeylCharacterStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  letI : Fintype (E →+* ℝ) := Fintype.ofFinite I
  IsIrreducibleCoefficient D ρ →
    ∀ χ : Subgroup.center G →* ℂˣ, HasCentralCharacter σ (D.coefficientRepresentation ρ) χ →
    ∀ μ : Measure G₁, μ.IsHaarMeasure →
    ∀ (P : RealRepresentation.{u,v,w,h} D C) (hP : IsPacketMember D C ρ μ χ P),
    ∀ (m : ℕ) (b : Basis (Fin m) L V₀) (place : I ≃ J)
      (B : (Pdiag).Base) (lam : characterLattice T),
      (∀ a : DiagonalRootIndex n J, a ∈ B.support → a.2.val.2.val = a.2.val.1.val + 1) →
      (diagonalSplitPinning n J ℂ B).IsHighestWeight
        (harrisSplitCoefficientRepresentation D C ρ b place) lam →
      ∀ (S : Submodule ℂ P.finitePart.toSubmodule) (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S)
        (hL : ∀ X x, x ∈ S → P.lie X x ∈ S),
        IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
          (restrictLieAction P.lie S hL) →
        let R₀ := harrisSummandAction P hP.1.1 hP.2.1 S hK hL
        letI : CompleteSpace (harrisSummandClosure P S) :=
          (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure.completeSpace_coe
        ∃ (Ψ : H → ℂ) (e : W),
          IsMultiplierOneRegularCharacter D C (fun g => R₀ g) μ χ Ψ ∧
          ∀ (g : H) (d : I → Fin n → ℂˣ), (∀ τ, Function.Injective (d τ)) →
            (∀ τ, pointMatrices D C g.val τ = Matrix.diagonal (fun j => (d τ j : ℂ))) →
            Ψ g⁻¹ = harrisInverseWeylQuotient C.distinguished (hn)
              (harrisShiftedCoefficientMonomial place lam) e (fun τ j => (d τ j : ℂ))

private theorem multiplierOneSwap_orders
    {D₂ : CentralSimpleUnitaryData E F A 2}
    {C₂ : HarrisSignatureCharts D₂.toSecondKindInvolution 2 Φ}
    (hone : ∀ τ : I, τ = C₂.distinguished)
    (g : Fin 2 → (multiplier D₂.rationalInvolution).ker) (x : I → Fin 2 → ℂ)
    (hdiag : ∀ i τ, pointMatrices D₂ C₂ (g i).val τ =
      Matrix.diagonal (harrisDiagonalOrder C₂ x i τ)) (i : Fin 2) :
    harrisRankTwoMultiplierOneSwap hone (g i) = g (Equiv.swap 0 1 i) := by
  apply Subtype.ext
  apply pointMatrices_injective D₂ C₂
  funext τ
  rw [coe_harrisRankTwoMultiplierOneSwap,
    HarrisRankTwo.pointMatrices_swap_conj_diagonal D₂ C₂ hone (hdiag i), hdiag]
  congr 1
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [harrisDiagonalOrder, hone τ, Equiv.swap_apply_def]

private theorem multiplierOneSwap_inv
    {D₂ : CentralSimpleUnitaryData E F A 2}
    {C₂ : HarrisSignatureCharts D₂.toSecondKindInvolution 2 Φ}
    (hone : ∀ τ : I, τ = C₂.distinguished) (g : (multiplier D₂.rationalInvolution).ker) :
    harrisRankTwoMultiplierOneSwap hone g⁻¹ = (harrisRankTwoMultiplierOneSwap hone g)⁻¹ := by
  apply Subtype.ext
  simp only [coe_harrisRankTwoMultiplierOneSwap, Subgroup.coe_inv, mul_inv_rev,
    HarrisRankTwo.swapPoint_inv, mul_assoc]

/-- A connected Weyl character formula for the multiplier-one summands
implies the regular elliptic character sum with the full-group measures. -/
abbrev HarrisEllipticCharacterWeylReductionStatement : Prop :=
  have := ‹FiniteDimensional L V₀›;
  HarrisMultiplierOneWeylCharacterStatement.{u,v,w,a,h} D C ρ →
    HarrisRegularEllipticCharacterSumStatement.{u,v,w,a,h} D C ρ

set_option maxHeartbeats 2400000 in
theorem harrisEllipticCharacterWeylReduction :
    HarrisEllipticCharacterWeylReductionStatement.{u,v,w,a,h} D C ρ := by
  intro hWeyl
  apply harrisEllipticCharacterNormalization D C ρ
  intro hirr χ hχ μ hμ P hP Θ hΘ d g hd hg
  let : Module.Finite ℚ A := D.finite_rat
  let : μ.IsHaarMeasure := hμ
  let _ : Fintype I := Fintype.ofFinite I
  let b := Module.finBasis L V₀
  let place : I ≃ J := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card).symm
  obtain ⟨B, lam, hB, hlam, hTr⟩ := harrisSplitCoefficientWeylTrace D C ρ b place hirr
  let f := harrisShiftedCoefficientMonomial place lam
  let x (τ : I) (j : Fin n) := (d τ j : ℂ)
  have hd' (τ : I) : Function.Injective (x τ) := Units.val_injective.comp (hd τ)
  have hden := harrisWeylDenominator_ne_zero (R := ℂ) hd'
  have hCoef : harrisFullWeylAlternant f x / harrisWeylDenominator x =
      harrisSplitDiagonalCoefficientTrace D C ρ d 1 := by
    have ht : harrisWeylDenominator x * harrisSplitDiagonalCoefficientTrace D C ρ d 1 =
        harrisFullWeylAlternant f x := by
      unfold f harrisShiftedCoefficientMonomial
      simpa only [Units.val_one, one_zpow, one_mul, x] using hTr d 1
    exact (div_eq_iff hden).mpr (by rw [mul_comm]; exact ht.symm)
  let y (i : Fin n) (τ : I) (j : Fin n) := d τ (harrisWeylTransposition C.distinguished (hn) i τ j)
  have hy (i : Fin n) (τ : I) :
      (fun j => (y i τ j : ℂ)) = harrisDiagonalOrder C x i τ := by
    by_cases ht : τ = C.distinguished <;>
      simp [y, x, harrisWeylTransposition, harrisDiagonalOrder, ht, Function.comp_def]
  have hy_inj (i : Fin n) (τ : I) : Function.Injective (y i τ) :=
    (hd τ).comp (harrisWeylTransposition C.distinguished (hn) i τ).injective
  have hy_mat (i : Fin n) (τ : I) : pointMatrices D C (g i).val τ =
      Matrix.diagonal (fun j => (y i τ j : ℂ)) := by rw [hy, hg]
  have hreg (i : Fin n) : IsRegularSemisimple D C (g i).val⁻¹ :=
    regular_inv_of_diagonal D C (hy_mat i) fun τ => Units.val_injective.comp (hy_inj i τ)
  have hsum (e : W) :
      (∑ i, harrisInverseWeylQuotient C.distinguished (hn) f e (fun τ j => (y i τ j : ℂ))) =
        ε * harrisSplitDiagonalCoefficientTrace D C ρ d 1 := by
    change (∑ i, harrisInverseWeylQuotient C.distinguished (hn) f e
      (fun τ j => x τ (harrisWeylTransposition C.distinguished (hn) i τ j))) = _
    rw [sum_harrisInverseWeylQuotient, hCoef]
  by_cases hexc : n = 2 ∧ ∀ τ : I, τ = C.distinguished
  · obtain ⟨rfl, hone⟩ := hexc
    refine ⟨fun h => (h ⟨rfl, hone⟩).elim, fun _ j => ?_⟩
    obtain ⟨S, hK, hL, hirrS, hPoint⟩ :=
      harrisRankTwoCharacterRestriction P hone hP.1.1 hP.2.1 ρ hirr hχ μ hP.1 hP.2.2 Θ hΘ
    obtain ⟨Ψ, e, hΨ, hValue⟩ :=
      hWeyl hirr χ hχ μ hμ P hP _ b place B lam hB hlam S hK hL hirrS
    have hj := hPoint Ψ hΨ (g j)⁻¹ (hreg j)
    rw [multiplierOneSwap_inv, multiplierOneSwap_orders hone g x hg] at hj
    have hPair :
        Ψ (g j)⁻¹ + Ψ (g (Equiv.swap 0 1 j))⁻¹ = ∑ i, Ψ (g i)⁻¹ := by
      rw [Fin.sum_univ_two]
      fin_cases j <;> simp [add_comm]
    change Θ ((g j)⁻¹).val = _
    rw [hj, hPair]
    simp_rw [fun i => hValue (g i) (y i) (hy_inj i) (hy_mat i)]
    exact hsum e
  · refine ⟨fun _ => ?_, fun h => (hexc h).elim⟩
    have hpos : 3 ≤ n ∨ ∃ τ : I, τ ≠ C.distinguished := by
      by_cases hlarge : 3 ≤ n
      · exact Or.inl hlarge
      · right
        by_contra hh
        have hne (τ : I) : τ = C.distinguished := not_not.mp fun ht => hh ⟨τ, ht⟩
        have hgt := D.rank_gt_one
        exact hexc ⟨by omega, hne⟩
    obtain ⟨S, hS, hirrS, hTop⟩ := harrisPositivePacketSummand P hP.2.1 hP.1.1 hpos
    obtain ⟨Ψ, e, hΨ, hValue⟩ :=
      hWeyl hirr χ hχ μ hμ P hP _ b place B lam hB hlam S hS.1 hS.2 hirrS
    have hPoint := eqOn_of_multiplierOneRegularCharacter_of_closure_eq_top D C ρ hirr hχ μ
      P hP.1.1 hP.2.1 S hS.1 hS.2 hTop hΘ Ψ hΨ
    have hTerms (i : Fin n) : Θ (g i).val⁻¹ =
        harrisInverseWeylQuotient C.distinguished (hn) f e (fun τ j => (y i τ j : ℂ)) := by
      calc
        _ = Ψ (g i)⁻¹ := hPoint (x := (g i)⁻¹) (hreg i)
        _ = _ := hValue (g i) (y i) (hy_inj i) (hy_mat i)
    simp_rw [hTerms]
    exact hsum e

end Langlands.Shimura.KottwitzReal
