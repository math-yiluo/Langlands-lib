import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Shimura.Unitary.KottwitzSplitChartPoints
import Langlands.Shimura.Unitary.UnitaryRegularFundamentalLemma

/-! # Reduction of the regular unitary chart to relative similitudes -/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

open NumberField
open Langlands.BaseChange.Unitary Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData (unitaryLevel)
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.UnitaryFundamentalLemma

section Coordinates

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {p n : ℕ} [Fact p.Prime] [NeZero n] {D : CentralSimpleUnitaryData E K A n}

local instance (v : FinitePlacesAbove E (rationalPrimePlace p)) :
    CharZero (v.1.adicCompletion E) :=
  Algebra.charZero_of_charZero E _

local instance (v : FinitePlacesAbove E (rationalPrimePlace p)) :
    ValuativeRel (v.1.adicCompletion E) :=
  FiniteCompletion.valuativeRel v.1

local instance (v : FinitePlacesAbove E (rationalPrimePlace p)) :
    IsNonarchimedeanLocalField (v.1.adicCompletion E) :=
  FiniteCompletion.isNonarchimedeanLocalField v.1

/-- The relative similitude datum at each place of the totally real field
above the rational prime. -/
abbrev UnitaryCMRelativeData (E : Type) [Field E] [NumberField E] (p n : ℕ) [Fact p.Prime] :=
  ∀ v : FinitePlacesAbove E (rationalPrimePlace p),
    UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} (v.1.adicCompletion E) n

/-- The relative cyclic action on the extension group with multiplier one. -/
def unitaryUpperAction (R : UnitaryCMRelativeData E p n)
    (v : FinitePlacesAbove E (rationalPrimePlace p)) :
    (R v).upper.multiplier.ker →* (R v).upper.multiplier.ker where
  toFun x := ⟨(R v).action x.val, by
    change (R v).upper.multiplier ((R v).action x.val) = 1
    rw [(R v).action_multiplier, show (R v).upper.multiplier x.val = 1 from x.property, map_one]⟩
  map_one' := by
    apply Subtype.ext
    exact (R v).action.toMonoidHom.map_one
  map_mul' x y := by
    apply Subtype.ext
    exact (R v).action.toMonoidHom.map_mul x.val y.val

/-- The multiplier-one groups recover the unitary and linear chart groups.
The coefficient involution identifies the relative scalar generator, and
the resulting action on linear points is the published chart twist. -/
def UnitaryCMChartComparison
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n) : Prop :=
  IsUnramifiedAt (rationalPrimePlace p) K →
  ∃ (R : UnitaryCMRelativeData E p n)
    (e₀ : (∀ v, (R v).base.multiplier.ker) ≃ₜ* UnitaryPoints p D)
    (eₑ : (∀ v, (R v).upper.multiplier.ker) ≃ₜ* LinearPoints K n p)
    (label : (Σ v, (R v).base.unitary.W) ≃ FinitePlacesAbove K (rationalPrimePlace p))
    (coeff : ∀ v w, (R v).base.unitary.B w ≃+* (label ⟨v, w⟩).1.adicCompletion K),
    (∀ v w, placeBelowSplit E (label ⟨v, w⟩) = v ∧
      label ⟨v, (R v).base.unitary.bar w⟩ = placeConj (E := E) _ (label ⟨v, w⟩)) ∧
    (∀ v, (R v).degree = 2 ∧
      ∃ eCM : (R v).extension.L ≃+* (R v).base.M,
        (∀ a, eCM (algebraMap (v.1.adicCompletion E) (R v).extension.L a) =
          (R v).base.scalar a) ∧
        ∀ s, eCM ((R v).generator s) = (R v).base.unitary.coefficientConjugation (eCM s)) ∧
    (∀ x v w, (chartUnit c (e₀ x)).val (label ⟨v, w⟩) =
      (((R v).base.matrixUnit (x v).val).val w).map (coeff v w)) ∧
    (∀ x, e₀ x ∈ unitaryLevel c ↔ ∀ v, (x v).val ∈ (R v).base.K.subgroup) ∧
    (∀ y, eₑ y ∈ linearLevel K n p ↔ ∀ v, (y v).val ∈ (R v).upper.K.subgroup) ∧
    (∀ y, eₑ (fun v => unitaryUpperAction R v (y v)) = chartTwist c (eₑ y)) ∧
    (∀ x, IsUnitaryRegularSemisimple c (e₀ x) ↔
      ∀ v, (R v).base.IsRegularSemisimple (x v).val) ∧
    ∀ x, IsUnitaryRegularSemisimple c (e₀ x) →
      (∀ y, IsUnitaryStablyConjugate (e₀ x) (e₀ y) ↔
        ∀ v, (R v).base.IsStablyConjugate (x v).val (y v).val) ∧
      (∀ y, IsUnitaryNormOf c (e₀ x) (eₑ y) ↔
        ∀ v, (R v).IsNormOf (x v).val (y v).val)

end Coordinates

/-- The two regular fundamental lemmas for relative similitudes imply the
spherical and unit statements on the unitary chart. -/
def UnitaryRegularFundamentalLemmaOfCore : Prop :=
  (∀ (F : Type) [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
      [IsNonarchimedeanLocalField F] (n : ℕ) [NeZero n],
    UnramifiedSimilitudeRegularFundamentalLemma.{0, 0, 0, 0, 0, 0, 0} (F := F) (n := n)) →
  (∀ (F : Type) [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
      [IsNonarchimedeanLocalField F] (n : ℕ) [NeZero n],
    UnramifiedSimilitudeRegularUnitFundamentalLemma.{0, 0, 0, 0, 0, 0, 0} (F := F) (n := n)) →
  UnitaryRegularSphericalFundamentalLemma ∧ UnitaryRegularUnitFundamentalLemma

end Langlands.Shimura.UnitaryFundamentalLemma
