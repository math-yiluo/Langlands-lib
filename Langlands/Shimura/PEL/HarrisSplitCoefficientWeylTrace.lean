import Langlands.GroupScheme.Rational.GeneralLinearProductWeylCharacter
import Langlands.GroupScheme.Rational.SplitHighestWeightClassificationProof
import Langlands.Shimura.PEL.HarrisEllipticWeylDenominator
import Langlands.Shimura.PEL.HarrisSplitCoefficientRepresentation

/-! # The Weyl trace of a Harris algebraic coefficient -/

noncomputable section

open CategoryTheory AlgebraicGeometry Algebra NumberField Module
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinearProduct
open scoped CategoryTheory.MonObj Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] {m : ℕ}
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  (b : Basis (Fin m) L W)

local notation "I" => (E →+* ℝ)
local notation "J" => Fin (Nat.card I)
local notation "coords" => Option (J × Fin n)
local notation "R" => CommRingCat.of ℂ
local notation "T" => diagonalFactorTorus n J R
local notation "P" => diagonalRootDatum n J ℂ
local notation "X" => splitTorus.characterLatticeEquiv ℂ coords
local notation "T₀" => Over.mk (𝟙 (Spec R))
local notation "Q" => diagonalRationalTorusCoordinates n J ℂ

private def placeDiagonalCoordinates (e : I ≃ J) (d : I → Fin n → ℂˣ) (c : ℂˣ) :
    coords → ℂˣ :=
  fun a => a.elim c fun p => d (e.symm p.1) p.2

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem diagonalPoint_inclusion (place : I ≃ J) (d : I → Fin n → ℂˣ) (c : ℂˣ) :
    (Q).symm (placeDiagonalCoordinates place d c) ≫ (diagonalFactorInclusion n J R).hom.hom =
      harrisSplitDiagonalRationalPoint place d c := by
  let t := placeDiagonalCoordinates place d c
  let s := (Q).symm t
  have hs : (Q) s = t := MulEquiv.apply_symm_apply _ _
  apply (harrisSplitRationalPointCoordinates (E := E) (n := n)).injective
  rw [harrisSplitDiagonalRationalPoint, MulEquiv.apply_symm_apply]
  change harrisSplitRationalPointCoordinates (E := E) (n := n)
    (s ≫ (diagonalFactorInclusion n J R).hom.hom) = _
  rw [harrisSplitRationalPointCoordinates, MulEquiv.trans_apply, pointsEquiv_diagonalFactorInclusion]
  apply Prod.ext
  · funext i
    change Matrix.GeneralLinearGroup.map
        (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.toRingHom
        (GeneralLinear.diagonalTorusUnits.{0} (Fin n) _
          (fun j => splitTorus.pointsEquiv coords T₀ s (some (i, j.down)))) = _
    rw [GeneralLinear.map_diagonalTorusUnits]
    change GeneralLinear.diagonalTorusUnits.{0} (Fin n) _
      (fun j => (Q) s (some (i, j.down))) = _
    rw [hs]
    rfl
  · change (Q) s none = c
    rw [hs]
    rfl

variable [Fintype (E →+* ℝ)]

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem diagonalAlternant_places (place : I ≃ J) (wt : coords → ℤ)
    (d : I → Fin n → ℂˣ) (c : ℂˣ) :
    diagonalAlternant n J ℂ wt (placeDiagonalCoordinates place d c) =
      (c : ℂ) ^ wt none *
        harrisFullWeylAlternant
          (fun y => ∏ τ, ∏ j, y τ j ^ wt (some (place τ, j)))
          (fun τ j => (d τ j : ℂ)) := by
  unfold diagonalAlternant harrisFullWeylAlternant
  change (c : ℂ) ^ wt none * _ = _
  congr 1
  let e : (J → Equiv.Perm (Fin n)) ≃ (I → Equiv.Perm (Fin n)) :=
    Equiv.arrowCongr place.symm (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun v => ?_
  unfold harrisWeylSign
  congr 1
  · refine Fintype.prod_equiv place.symm _ _ fun i => ?_
    simp [e, Equiv.arrowCongr]
  · refine Fintype.prod_equiv place.symm _ _ fun i => ?_
    simp [e, Equiv.arrowCongr, placeDiagonalCoordinates]

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem diagonalAlternant_shift (place : I ≃ J) (d : I → Fin n → ℂˣ) (c : ℂˣ) :
    diagonalAlternant n J ℂ ((X) (diagonalWeylShift n J ℂ)) (placeDiagonalCoordinates place d c) =
      harrisWeylDenominator (fun τ j => (d τ j : ℂ)) := by
  rw [diagonalAlternant_places, diagonalWeylShift, AddEquiv.apply_symm_apply,
    harrisWeylDenominator_eq_alternant]
  simp only [Option.elim_none, zpow_zero, one_mul, Option.elim_some, zpow_natCast]

include C in
/-- The diagonal trace of an irreducible coefficient is given by the full Weyl
alternant of its shifted highest weight, multiplied by the scalar monomial and
with the Weyl denominator cleared. -/
def HarrisSplitCoefficientWeylTraceStatement (e : I ≃ J) : Prop :=
  IsIrreducibleCoefficient D ρ →
    ∃ (B : (P).Base) (lam : characterLattice T),
      (∀ a : DiagonalRootIndex n J, a ∈ B.support → a.2.val.2.val = a.2.val.1.val + 1) ∧
      (diagonalSplitPinning n J ℂ B).IsHighestWeight
        (harrisSplitCoefficientRepresentation D C ρ b e) lam ∧
      ∀ (d : I → Fin n → ℂˣ) (c : ℂˣ),
        let wt := (X) (lam + diagonalWeylShift n J ℂ)
        harrisWeylDenominator (fun τ j => (d τ j : ℂ)) *
          harrisSplitDiagonalCoefficientTrace D C ρ d c =
          (c : ℂ) ^ wt none *
            harrisFullWeylAlternant
              (fun y => ∏ τ, ∏ j, y τ j ^ wt (some (e τ, j)))
              (fun τ j => (d τ j : ℂ))

set_option maxHeartbeats 600000 in
theorem harrisSplitCoefficientWeylTrace (place : I ≃ J) :
    HarrisSplitCoefficientWeylTraceStatement D C ρ b place := by
  intro hirr
  let r := harrisSplitCoefficientRepresentation D C ρ b place
  have hr : r.IsIrreducible :=
    (harrisSplitCoefficientRepresentationComparison D C ρ b place).1 hirr
  obtain ⟨B, hB⟩ := exists_diagonalRootDatum_base n J ℂ
  obtain ⟨lam, _, hlam, _⟩ :=
    (diagonalSplitPinning n J ℂ B).exists_isHighestWeight_isRealizedBy_intertwines r hr
  change characterLattice T at lam
  refine ⟨B, lam, hB, hlam, ?_⟩
  intro d c
  let t := placeDiagonalCoordinates place d c
  let s := (Q).symm t
  have h := diagonalWeylCharacterTrace n J ℂ B hB m r lam s hlam
  change diagonalAlternant n J ℂ ((X) (diagonalWeylShift n J ℂ)) ((Q) ((Q).symm t)) *
      Matrix.trace (r.rationalMatrix ((Q).symm t ≫ (diagonalFactorInclusion n J R).hom.hom) :
        Matrix (Fin m) (Fin m) ℂ) =
    diagonalAlternant n J ℂ ((X) (lam + diagonalWeylShift n J ℂ)) ((Q) ((Q).symm t)) at h
  rw [MulEquiv.apply_symm_apply, diagonalPoint_inclusion, diagonalAlternant_shift,
    diagonalAlternant_places] at h
  have htrace := (harrisSplitCoefficientRepresentationComparison D C ρ b place).2 d c
  change Matrix.trace (r.rationalMatrix (harrisSplitDiagonalRationalPoint place d c) :
    Matrix (Fin m) (Fin m) ℂ) = _ at htrace
  rw [htrace] at h
  exact h

end Langlands.Shimura.KottwitzReal
