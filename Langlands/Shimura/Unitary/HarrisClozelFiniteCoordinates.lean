import Langlands.Shimura.Unitary.HarrisClozelSplitPlaceMatching
import Langlands.Shimura.Unitary.HarrisClozelNonsplitPlaceMatching
import Langlands.Shimura.Unitary.HarrisClozelSignPlaceComplement

/-! # Finite components under restriction to the rational places -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj
open Langlands.Global.AdelicFunctoriality
open scoped NumberField PlaceFactor

private theorem placeTensorEquiv_adeleProjection {K L B : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [Ring B] [Algebra K B] [Algebra L B]
    [IsScalarTower K L B] (e : Adeles K ⊗[K] B ≃+* Adeles L ⊗[L] B)
    (he : ∀ (x : Adeles K) (a : B), e (x ⊗ₜ[K] a) = adeleInclusion x ⊗ₜ[L] a)
    (q : Global.FinitePlace K) (v : FinitePlacesAbove L q) (z : Adeles K ⊗[K] B) :
    PlaceTensor.placeTensorEquiv q B (changeCoefficients (adeleProjection K (.inr q)) z) v =
      changeCoefficients (adeleProjection L (.inr v.1)) (e z) := by
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => simp only [_root_.map_add, Pi.add_apply, hz, ht]
  | tmul x a =>
    rw [he, changeCoefficients_tmul, changeCoefficients_tmul, PlaceTensor.placeTensorEquiv_tmul]
    obtain ⟨p, hp⟩ := v
    have h : p.under (𝓞 K) = q := finitePlacesAbove_under q ⟨p, hp⟩
    subst q
    rfl

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "AG" => AdelicGroupPoints F Gd
local notation "GQ" => divisionRationalGroup D
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "rcoord" =>
  FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (CommAlgCat.of ℚ (Adeles ℚ))

variable [FiniteDimensional E A]

/-- The factor indexed by a place of the real subfield is evaluation of the
adelic tensor over that field at this place. -/
theorem placeFactorsEquiv_atPlace_val (q : Global.FinitePlace ℚ) (v : FinitePlacesAbove E q)
    (x : AG) :
    (placeFactorsEquiv D q (atPlace ℚ GQ (.inr q) (divisionRationalAdelicEquiv D x)) v).val =
      changeCoefficients (adeleProjection E (.inr v.1)) (coord x).val := by
  rw [placeFactorsEquiv_val, affinePointsEquiv_atPlace,
    ← divisionRationalAdelicUnits_rcoord D x, divisionRationalAdelicUnits_val]
  exact placeTensorEquiv_adeleProjection (rationalTensorAdelesEquiv E A).toRingEquiv
    (rationalTensorAdelesEquiv_tmul E A) q v (rcoord (divisionRationalAdelicEquiv D x)).val

set_option hygiene false in
local notation "Gp[" w "]" => PlaceGroupPoints F Gd (.inr w)

/-- The division factor over a finite place of the real subfield, in the coordinates
of all CM places above it. -/
def finiteDivisionFactors (v : Global.FinitePlace E) :
    (v.adicCompletion E ⊗[E] A)ˣ ≃ₜ* ∀ w : FinitePlacesAbove F v, Gp[w.1] := by
  let chart (w : FinitePlacesAbove F v) := FiniteAlgebraUnits.affinePointsContinuousEquiv
    (R := w.1.adicCompletion F) (Module.finBasis F A)
  exact (PlaceTensor.placeUnitsContinuousEquiv (E := E) (F := F) (A := A) v).trans
    { toMulEquiv := MulEquiv.piCongrRight fun w => (chart w).toMulEquiv.symm
      continuous_toFun := continuous_pi fun w =>
        (chart w).symm.continuous.comp (continuous_apply w)
      continuous_invFun := continuous_pi fun w => (chart w).continuous.comp (continuous_apply w) }

/-- Projecting successively at the rational prime, the real subfield place and the
CM place gives the ordinary adelic component at the CM place. -/
theorem finiteDivisionFactors_atPlace (q : Global.FinitePlace ℚ) (v : FinitePlacesAbove E q)
    (w : FinitePlacesAbove F v.1) (x : AG) :
    finiteDivisionFactors (F := F) (A := A) v.1
      (placeFactorsEquiv D q (atPlace ℚ GQ (.inr q) (divisionRationalAdelicEquiv D x)) v) w =
        atPlace F Gd (.inr w.1) x := by
  let e := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
    (placeCompletion F (.inr w.1))
  apply e.injective
  change e (e.symm _) = _
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  change PlaceTensor.placeTensorEquiv v.1 A
    (placeFactorsEquiv D q (atPlace ℚ GQ (.inr q) (divisionRationalAdelicEquiv D x)) v).val w =
      (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F (.inr w.1))
        (atPlace F Gd (.inr w.1) x)).val
  rw [placeFactorsEquiv_atPlace_val]
  refine (placeTensorEquiv_adeleProjection (divisionTensorAdelesEquiv E F A).toRingEquiv
    (fun x a => divisionTensorAdelesEquiv_tmul x a) v.1 w (coord x).val).trans ?_
  rw [divisionAdelicTensorUnitsEquiv_atPlace_val (E := E), ← divisionTensorAdelesEquiv_place]
  rfl

open Classical FiniteUnitary KottwitzLocal

variable (v : Global.FinitePlace E) (φ : ∀ w : Global.FinitePlace F, Gp[w] → ℂ)

/-- Group together all the tests above a finite place of the real subfield. -/
def finiteDivisionProduct (y : (v.adicCompletion E ⊗[E] A)ˣ) : ℂ :=
  ∏ w : FinitePlacesAbove F v, φ w.1 (finiteDivisionFactors v y w)

theorem finiteDivisionProduct_atPlace (q : Global.FinitePlace ℚ) (u : FinitePlacesAbove E q)
    (x : AG) :
    finiteDivisionProduct u.1 φ
        (placeFactorsEquiv D q (atPlace ℚ GQ (.inr q) (divisionRationalAdelicEquiv D x)) u) =
      ∏ w : FinitePlacesAbove F u.1, φ w.1 (atPlace F Gd (.inr w.1) x) := by
  unfold finiteDivisionProduct
  exact Finset.prod_congr rfl fun w _ => congrArg (φ w.1) (finiteDivisionFactors_atPlace D q u w x)

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  [FiniteDimensional E A]

variable [IsCMField F]

theorem finiteDivisionProduct_split (p : Global.FinitePlace F) [hp : p.asIdeal.LiesOver v.asIdeal]
    (hs : IsSplitPlace E F v) (y : (v.adicCompletion E ⊗[E] A)ˣ) :
    finiteDivisionProduct v φ y =
      φ p (splitFactorContinuousEquiv v p hs y).1 *
      φ (conjFinitePlace E p) (splitFactorContinuousEquiv v p hs y).2 := by
  let w : FinitePlacesAbove F v := ⟨p, hp⟩
  let w' : FinitePlacesAbove F v :=
    ⟨conjFinitePlace E p, conjPlace_liesOver_of_liesOver v p⟩
  have h := splitPlaceConjugatePair E F v hs p hp
  have hn : w ≠ w' := fun he => h.1 (congrArg Subtype.val he)
  have he : (Finset.univ : Finset (FinitePlacesAbove F v)) = {w, w'} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (h.2.2 t.1 t.2).imp Subtype.ext Subtype.ext
  unfold finiteDivisionProduct
  rw [he, Finset.prod_pair hn]
  rfl

/-- At a nonsplit place the only component gives a topological group isomorphism. -/
def nonsplitDivisionFactor (hv : ¬ IsSplitPlace E F v) :
    (v.adicCompletion E ⊗[E] A)ˣ ≃ₜ* Gp[(placeAbove F v).1] := by
  let : Unique (FinitePlacesAbove F v) := ⟨⟨placeAbove F v⟩, eq_placeAbove_of_nonsplit v hv⟩
  let H := fun w : FinitePlacesAbove F v => Gp[w.1]
  exact (finiteDivisionFactors (F := F) (A := A) v).trans
    { toMulEquiv := MulEquiv.piUnique H
      continuous_toFun := (Homeomorph.piUnique H).continuous
      continuous_invFun := (Homeomorph.piUnique H).symm.continuous }

omit [IsCMField F] in
theorem finiteDivisionProduct_nonsplit (hv : ¬ IsSplitPlace E F v)
    (y : (v.adicCompletion E ⊗[E] A)ˣ) :
    finiteDivisionProduct v φ y = φ (placeAbove F v).1 (nonsplitDivisionFactor v hv y) := by
  have he : (Finset.univ : Finset (FinitePlacesAbove F v)) = {placeAbove F v} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact eq_placeAbove_of_nonsplit v hv t
  unfold finiteDivisionProduct
  rw [he, Finset.prod_singleton]
  rfl

end Langlands.Shimura.HarrisClozel
