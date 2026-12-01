import Langlands.Global.Factors.RelativeLocalOperationTransport
import Langlands.Global.Factors.RelativeArithmeticPoleOrder
import Langlands.Global.Factors.RelativeAutomorphicPoleOrder
import Langlands.Weil.Representation.SubquotientContinuity
import Langlands.Global.Factors.CuspidalPairFiniteLayer
import Langlands.Correspondence.RankOneArithmeticEpsilonData

/-!
# Pole formulas at `s = 0` for witnessed relative pairs

For witnessed generators `d`, `e` at a finite place `v`:

* the arithmetic pair factor `L(s, S_{d,v} ⊗ S_{e,v}^∨)`, along the local maps carried
  by `d` and `e`, has order `-⟨w_d, w_e⟩` at `s = 0`;
* for every nontrivial additive character and every self-dual measure, the
  automorphic pair factor `1 / P(q^(-s))` of the local component of `d` and the
  actual smooth contragredient of the local component of `e` has order
  `-⟨a_d, a_e⟩` at `s = 0`.
-/

noncomputable section

set_option autoImplicit false

universe uF uW uP

open Polynomial

namespace Langlands.Global.PoleComparison

open Langlands.VirtualRepresentation Langlands.VirtualRepresentation.RelativeGlobal
open Langlands.Global.CompletionPadic Langlands.ClassFieldTheory.Global

variable (F E : Type uF) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [CompactSpace (AdeleQuotient F)]
  (c : FundamentalClass.ClassFamily.{uF}) (v : FinitePlace F)

/-- The local component of the dual Weil representation of a witnessed generator is
continuous. -/
theorem witnessed_dual_isContinuous (e : WitnessedGenerator.{uF, uW, uP} F E c v) :
    (RelativeWeilGroup.localComponent e.weil.dual e.localMap).IsContinuous :=
  (FiniteRepresentation.isContinuous_iff_of_equiv
    (Langlands.VirtualRepresentation.RelativeGlobal.localComponentDualEquiv F E c v e.weil e.localMap)).mpr
    ((FiniteRepresentation.isContinuous_dual_iff _).mpr
      (RelativeWeilGroup.localComponent_isContinuous e.localMap e.associated.1))

/-- The dual of the Weil element of a witnessed generator expands the local
component of the dual Weil representation. -/
theorem witnessed_dual_expansion (e : WitnessedGenerator.{uF, uW, uP} F E c v) :
    LocalWeil.ExactExpansion (padicField v)
      (ExactGrothendieckGroup.ofRepresentation _
        ⟨RelativeWeilGroup.localComponent e.weil.dual e.localMap,
          witnessed_dual_isContinuous F E c v e⟩)
      (LocalWeil.includeUnitary (padicField v)
        (LocalWeil.unitaryDualLatticeEquiv (padicField v) e.weilElement)) := by
  have h := e.weil_expansion.unitaryDual
  rw [ExactGrothendieckGroup.ofRepresentation_eq_of_equiv _
    (A := ⟨RelativeWeilGroup.localComponent e.weil.dual e.localMap,
      witnessed_dual_isContinuous F E c v e⟩)
    (B := ⟨FiniteRepresentation.dual (RelativeWeilGroup.localComponent e.weil e.localMap),
      (FiniteRepresentation.isContinuous_dual_iff _).mpr
        (RelativeWeilGroup.localComponent_isContinuous e.localMap e.associated.1)⟩)
    (Langlands.VirtualRepresentation.RelativeGlobal.localComponentDualEquiv F E c v e.weil e.localMap)]
  unfold localExactClass at h
  rw [ExactGrothendieckGroup.continuousDual_ofRepresentation] at h
  exact h

/-- The arithmetic pair factor of a witnessed pair is the virtual pair factor of the
first Weil element with the dual of the second. -/
theorem witnessed_arithmeticPairLFactor (d e : WitnessedGenerator.{uF, uW, uP} F E c v) :
    Correspondence.arithmeticPairLFactor (padicField v)
        (RelativeWeilGroup.localPairClass d.weil d.localMap)
        (RelativeWeilGroup.localPairClass e.weil.dual e.localMap) =
      LocalWeil.unitaryPairLFactor (padicField v) d.weilElement
        (LocalWeil.unitaryDualLatticeEquiv (padicField v) e.weilElement) :=
  (LocalWeil.unitaryPairLFactor_eq_of_expansion (padicField v) _ _ _ _ d.weil_expansion
    (witnessed_dual_expansion F E c v e)).symm

omit [CompactSpace (AdeleQuotient F)] in
theorem one_lt_residueCardinality :
    1 < (padicField v).canonicalTopologicalData.residueCardinality :=
  (padicField v).canonicalTopologicalData.residueCardinality_gt_one

/-- The arithmetic pole formula for witnessed pairs. -/
theorem meromorphicOrderAt_witnessedArithmeticPairFunction
    (d e : WitnessedGenerator.{uF, uW, uP} F E c v) :
    meromorphicOrderAt (witnessedArithmeticPairFunction F E c v d e) 0 =
      ((-pairing d.weilElement e.weilElement : ℤ) : WithTop ℤ) := by
  have hne : LocalWeil.unitaryPairLFactor (padicField v) d.weilElement
      (LocalWeil.unitaryDualLatticeEquiv (padicField v) e.weilElement) ≠ 0 := by
    rw [LocalWeil.unitaryPairLFactor_eq_exact]
    exact Units.ne_zero _
  unfold witnessedArithmeticPairFunction relativeSpectralFunction
  rw [witnessed_arithmeticPairLFactor,
    meromorphicOrderAt_spectral_zero_eq (one_lt_residueCardinality F v) hne,
    orderAtOneInt_unitaryPairLFactor, LocalWeil.unitaryDualLatticeEquiv_apply_apply]
  rfl

/-- The arithmetic pair functions are meromorphic everywhere. -/
theorem meromorphicAt_witnessedArithmeticPairFunction
    (d e : WitnessedGenerator.{uF, uW, uP} F E c v) (s : ℂ) :
    MeromorphicAt (witnessedArithmeticPairFunction F E c v d e) s :=
  meromorphicAt_spectral (one_lt_residueCardinality F v) _ s

/-! ### The automorphic side -/

section Automorphic

local instance relativeWitnessedPoleOrderFieldTopology : TopologicalSpace (padicField v).Carrier :=
  (padicField v).canonicalTopologicalData.topology

local instance relativeWitnessedPoleOrderGLTopology (n : ℕ) :
    TopologicalSpace (GeneralLinear n (padicField v).Carrier) :=
  (padicField v).canonicalGeneralLinearTopology n

local instance relativeWitnessedPoleOrderGLTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (GeneralLinear n (padicField v).Carrier) :=
  (padicField v).canonicalGeneralLinearTopologicalGroup n

/-- The actual local component of a witnessed generator, as an irreducible admissible
object. -/
abbrev witnessedLocalObject (d : WitnessedGenerator.{uF, uW, uP} F E c v) :
    Correspondence.AutomorphicObject.{uF, uF} (padicField v) d.rankIndex.succPNat :=
  (d.presentation.localComponent v).padicObject d.local_irreducible d.local_admissible

/-- The actual smooth contragredient of the local component of a witnessed generator. -/
def witnessedDualObject (e : WitnessedGenerator.{uF, uW, uP} F E c v) :
    Correspondence.AutomorphicObject.{uF, uF} (padicField v) e.rankIndex.succPNat :=
  IrreducibleAdmissibleRep.contragredient
    (GeneralLinear.compactOpen_cofinal (padicField v) (padicField v).canonicalTopologicalData
      (e.rankIndex.succPNat : ℕ))
    (witnessedLocalObject F E c v e)

/-- The class of the smooth contragredient of the local component. -/
def witnessedDualClass (e : WitnessedGenerator.{uF, uW, uP} F E c v) :
    Correspondence.AutomorphicClass.{uF, uF} (padicField v) e.rankIndex.succPNat :=
  Correspondence.automorphicClassOf _ (witnessedDualObject F E c v e)

theorem witnessedDualClass_isSmoothDual (e : WitnessedGenerator.{uF, uW, uP} F E c v) :
    Correspondence.IsSmoothDual (padicField v) (witnessedLocalClass F E c v e)
      (witnessedDualClass F E c v e) :=
  ⟨witnessedLocalObject F E c v e, witnessedDualObject F E c v e, rfl, rfl,
    ⟨Representation.Equiv.refl (smoothContragredient
      (witnessedLocalObject F E c v e).obj.representation)⟩⟩

/-- The smooth contragredient of the local component is supported on the dual of the
automorphic element. -/
theorem witnessedDualObject_support (e : WitnessedGenerator.{uF, uW, uP} F E c v) :
    PadicSupercuspidal.IsUnitaryLatticeSupport (padicField v)
      (witnessedDualObject F E c v e).obj
      (PadicSupercuspidal.unitaryContragredientLatticeEquiv (padicField v)
        e.automorphicElement) := by
  have h := PadicSupercuspidal.isUnitaryLatticeSupport_contragredient (padicField v)
    e.automorphic_support
  exact h

/-- The automorphic pole formula for witnessed pairs: for every nontrivial additive
character and every self-dual measure, the pair L-polynomial of the local component of
`d` and the contragredient of the local component of `e` has `1` as a root of
multiplicity `⟨a_d, a_e⟩`. -/
theorem witnessed_rootMultiplicity_one
    {ψ : Correspondence.NontrivialAdditiveCharacter (padicField v)}
    {ν : Correspondence.LocalAdditiveHaarMeasure (padicField v)}
    (hν : Correspondence.IsSelfDualMeasure (padicField v) ψ ν)
    (d e : WitnessedGenerator.{uF, uW, uP} F E c v) {P : ℂ[X]}
    (hP : Correspondence.IsAutomorphicPairLPolynomial (padicField v) ψ ν
      (witnessedLocalClass F E c v d) (witnessedDualClass F E c v e) P) :
    (P.rootMultiplicity 1 : ℤ) = pairing d.automorphicElement e.automorphicElement := by
  have h := PadicSupercuspidal.rootMultiplicity_one_of_isAutomorphicPairLPolynomial hν
    (witnessedLocalObject F E c v d) (witnessedDualObject F E c v e) d.automorphic_support
    (witnessedDualObject_support F E c v e) hP
  rw [PadicSupercuspidal.unitaryContragredientLatticeEquiv_apply_apply] at h
  exact h

/-- The order at `s = 0` of the automorphic factor `1 / P(q^(-s))` of a witnessed pair. -/
theorem meromorphicOrderAt_witnessedAutomorphic
    {ψ : Correspondence.NontrivialAdditiveCharacter (padicField v)}
    {ν : Correspondence.LocalAdditiveHaarMeasure (padicField v)}
    (hν : Correspondence.IsSelfDualMeasure (padicField v) ψ ν)
    (d e : WitnessedGenerator.{uF, uW, uP} F E c v) {P : ℂ[X]}
    (hP : Correspondence.IsAutomorphicPairLPolynomial (padicField v) ψ ν
      (witnessedLocalClass F E c v d) (witnessedDualClass F E c v e) P) :
    meromorphicOrderAt (relativeSpectralFunction F v
        (Correspondence.automorphicPairLFactor ⟨P, hP⟩ : RatFunc ℂ)) 0 =
      ((-pairing d.automorphicElement e.automorphicElement : ℤ) : WithTop ℤ) := by
  unfold relativeSpectralFunction
  rw [Correspondence.coe_automorphicPairLFactor,
    meromorphicOrderAt_spectral_inv_zero (one_lt_residueCardinality F v) hP.ne_zero,
    witnessed_rootMultiplicity_one F E c v hν d e hP]

end Automorphic

/-! ### Assembly from equality of pairings -/

/-- If the Weil and automorphic pairings of witnessed generators agree, the certified
pole comparisons hold, for every nontrivial additive character. -/
theorem relativeCertifiedPoleComparisons_of_pairing_eq
    (ψ : Correspondence.NontrivialAdditiveCharacter (padicField v))
    (hgram : ∀ d e : WitnessedGenerator.{uF, uW, uP} F E c v,
      pairing d.weilElement e.weilElement = pairing d.automorphicElement e.automorphicElement) :
    RelativeCertifiedPoleComparisons.{uF, uW, uP} F E c v ψ := by
  refine ⟨?_, fun ν hν => ?_⟩
  · obtain ⟨ν, hν, -⟩ := Correspondence.existsUnique_localSelfDualMeasure (padicField v) ψ
    exact ⟨ν, hν⟩
  · have hex : ∀ d e : WitnessedGenerator.{uF, uW, uP} F E c v,
        ∃ P : ℂ[X], Correspondence.IsAutomorphicPairLPolynomial (padicField v) ψ ν
          (witnessedLocalClass F E c v d) (witnessedDualClass F E c v e) P := fun d e =>
      CuspidalPairFunctionalEquation.exists_isAutomorphicPairLPolynomial (padicField v) ψ hν
        _ _
    choose P hP using hex
    let right : WitnessedGenerator.{uF, uW, uP} F E c v →
        WitnessedGenerator.{uF, uW, uP} F E c v → ℂ → ℂ := fun j k =>
      relativeSpectralFunction F v (Correspondence.automorphicPairLFactor ⟨P j k, hP j k⟩)
    have hl : ∀ j k, MeromorphicAt (witnessedArithmeticPairFunction F E c v j k) 0 :=
      fun j k => meromorphicAt_witnessedArithmeticPairFunction F E c v j k 0
    have hr : ∀ j k, MeromorphicAt (right j k) 0 :=
      fun j k => meromorphicAt_spectral (one_lt_residueCardinality F v) _ 0
    have hlo := meromorphicOrderAt_witnessedArithmeticPairFunction F E c v
    have hro : ∀ j k, meromorphicOrderAt (right j k) 0 =
        ((-pairing j.automorphicElement k.automorphicElement : ℤ) : WithTop ℤ) :=
      fun j k => meromorphicOrderAt_witnessedAutomorphic F E c v hν j k (hP j k)
    obtain ⟨b, hb⟩ := exists_regularPairComparisonsAt (A := FinitePlace F) (B := FinitePlace F)
      (witnessedArithmeticPairFunction F E c v) right 0 hl hr
      (fun j k => by rw [hlo, hro, hgram]) (fun j k => by rw [hlo]; exact WithTop.coe_ne_top)
    exact ⟨{ dualClass := witnessedDualClass F E c v
             dual_spec := witnessedDualClass_isSmoothDual F E c v
             polynomial := P
             polynomial_spec := hP
             leftPlaces := fun _ _ => ∅
             rightPlaces := fun _ _ => ∅
             leftOmitted := fun _ _ _ _ => 1
             rightOmitted := fun _ _ _ _ => 1
             leftBoundary := b
             rightBoundary := fun _ _ _ => 1 }, hb, hlo, hro⟩

end Langlands.Global.PoleComparison
