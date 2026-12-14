import Langlands.Shimura.Unitary.KottwitzCMCoordinates
import Langlands.Shimura.Unitary.KottwitzRelativeDatum
import Langlands.BaseChange.Unitary.SimilitudeChartGroup

/-! # The common multiplier chart on the CM completions -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.BaseChange Langlands.BaseChange.Unitary Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.KottwitzLocal.RelativeCM
open KottwitzUnramified KottwitzDual
attribute [local instance] splitGeometricBaseAlgebra FrobeniusExtension.scalarAlgebra

universe u v t
variable {E : Type u} {K : Type v} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] {p l : ℕ} [Fact p.Prime]

local notation "P" => rationalPrimePlace p
local notation "V" => FinitePlacesAbove E P
local notation "W" => fun i : V => FinitePlacesAbove K (Subtype.val i)
local notation "Ev" => fun i : V => adicCompletion E (Subtype.val i)

attribute [local instance] cmCharZero cmValRel cmLocal
local instance : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
local instance : ValuativeRel (BaseField p) := FiniteCompletion.valuativeRel (rationalPrimePlace p)
local instance : IsNonarchimedeanLocalField (BaseField p) :=
  FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
local instance (G : PadicField.{t} p) : CharZero G.Carrier := Algebra.charZero_of_charZero (Padic p) _
local instance : Algebra ℚ (BaseField p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

variable (i : FinitePlacesAbove E (rationalPrimePlace p)) (n : ℕ)
    (hp : IsUnramifiedAt (rationalPrimePlace p) K) (D : FrobeniusExtension.{t} p l)

omit [IsTotallyReal E] [IsTotallyComplex K] [Algebra.IsQuadraticExtension E K] in
theorem lower_unramified (E : Type u) [Field E] [NumberField E] [Algebra E K]
    (hp : IsUnramifiedAt (rationalPrimePlace p) K) : IsUnramifiedAt (rationalPrimePlace p) E := by
  intro v
  obtain ⟨w⟩ : Nonempty (FinitePlacesAbove K v.1) := inferInstance
  have hw := hp (cmLabel ⟨v,w⟩)
  change w.1.asIdeal.ramificationIdx (𝓞 ℚ) = 1 at hw
  rw [Ideal.ramificationIdx_tower (R := 𝓞 ℚ) v.1.asIdeal w.1.asIdeal] at hw
  exact Nat.eq_one_of_dvd_one ⟨w.1.asIdeal.ramificationIdx (𝓞 E), hw.symm⟩

local instance completionModule : IsModuleTopology (BaseField p) (Ev i) := by
  let : NontriviallyNormedField (BaseField p) :=
    Langlands.Global.AdelicSpaceLocalFields.normedField (𝓞 ℚ) ℚ (rationalPrimePlace p)
  exact isModuleTopologyOfFiniteDimensional

local instance liesOverPrime (w : W i) : w.1.asIdeal.LiesOver (P).asIdeal :=
  (cmLabel ⟨i,w⟩).2

local instance fibreTower (w : W i) : IsScalarTower (BaseField p) (Ev i) (w.1.adicCompletion K) :=
  by
    have hd := denseRange_algebraMap (K := ℚ) (v := P)
    have h1 : Continuous ((FiniteExtension.completionMap i.1 w.1).comp
        (FiniteExtension.completionMap P i.1)) :=
      (FiniteExtension.continuous_completionMap i.1 w.1).comp
        (FiniteExtension.continuous_completionMap P i.1)
    have heq := hd.equalizer h1 (FiniteExtension.continuous_completionMap P w.1) (funext fun x => by
      simp only [Function.comp_apply, RingHom.coe_comp, FiniteExtension.completionMap_coe]
      rw [IsScalarTower.algebraMap_apply ℚ E K])
    exact IsScalarTower.of_algebraMap_eq fun x => (congrFun heq x).symm

omit [IsTotallyReal E] [IsTotallyComplex K] [Algebra.IsQuadraticExtension E K] in
theorem fibre_inertia (i : FinitePlacesAbove E (rationalPrimePlace p))
    (hp : IsUnramifiedAt (rationalPrimePlace p) K) (w : FinitePlacesAbove K i.1) :
    InertiaFixed p (w.1.adicCompletion K) :=
  InertiaFixed.completion p (cmLabel ⟨i,w⟩) hp

local instance fibreContinuous (w : (cmCoordinates i n hp).U.W) :
    ContinuousSMul (BaseField p) ((cmCoordinates i n hp).U.B w) := by
  change FinitePlacesAbove K i.1 at w
  exact inferInstanceAs (ContinuousSMul (BaseField p) (w.1.adicCompletion K))

/-- The factor indexed by one completion of the totally real subfield. -/
abbrev factor :=
  @FrobeniusExtension.relativeDatum p l n _ D (Ev i) _ _ _ _ _ _ inferInstance inferInstance
    (cmCoordinates i n hp) _ inferInstance inferInstance
    (InertiaFixed.completion p i (lower_unramified E hp)) (fibre_inertia i hp)
    (fibreContinuous i n hp)

/-- Relative factors with common multiplier and simultaneous Frobenius. -/
def chart (E : Type u) [Field E] [NumberField E] [IsTotallyReal E]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] (n : ℕ)
    (hp : IsUnramifiedAt (rationalPrimePlace p) K) (D : FrobeniusExtension.{t} p l) :
    SimilitudeChartDatum.{0,t,v,v,max v t,max v t,max u t,max u t} (F₀ := BaseField p)
      (fun i : FinitePlacesAbove E (rationalPrimePlace p) => i.1.adicCompletion E) n where
  extension := D.scalarCoordinates
  degree := l
  generator := D.scalarGenerator
  cyclic := D.scalarGenerator_cyclic
  relative i := factor i n hp D
  degree_eq _ := rfl
  tensor i := (D.relativeTensor (InertiaFixed.completion p i (lower_unramified E hp))).toRingEquiv
  tensor_left i a := (D.relativeTensor (InertiaFixed.completion p i (lower_unramified E hp))).commutes a
  tensor_generator i := D.relativeGenerator_tmul (InertiaFixed.completion p i (lower_unramified E hp))

end Langlands.Shimura.KottwitzLocal.RelativeCM
