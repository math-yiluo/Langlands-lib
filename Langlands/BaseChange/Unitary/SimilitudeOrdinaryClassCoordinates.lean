import Langlands.BaseChange.Unitary.SimilitudeAdelicClassInvariance
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryLiftCount
import Langlands.BaseChange.Unitary.SimilitudeNormFibreClassLocalization
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryAdelicConjugator
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryGramObstruction
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryGramRealization
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryNormOne
import Langlands.TraceFormula.DivisionAlgebraTraceMatching

/-! # Norm coordinates on the ordinary similitude stable class -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.CentralSimple
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.SU3Root (conjugation conjugation_unique)
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace SimilitudeTorus

section GramWitness

variable {k K P B R S : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  {s : AlgebraInvolution k B} {g : s.similitudes}
  (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g)

/-- A point obtained by Gram conjugation, with the Gram written in the fixed
centralizer algebra. -/
structure OrdinaryGramWitness (y : (s.baseChange R).similitudes) where
  conjugator : (R ⊗[k] B)ˣ
  commutes : Commute ((s.baseChange R).leftGram conjugator)
    ((s.baseChange R).underlyingUnit (s.diagonalPoints R g))
  point_eq : (s.baseChange R).conjugateByWithGram (s.diagonalPoints R g) conjugator commutes = y
  parameter : (FixedAlgebra k K R)ˣ
  gram_eq : gramFixedUnits e parameter = (s.baseChange R).leftGram conjugator

namespace OrdinaryGramWitness

variable {e} {y z : (s.baseChange R).similitudes}

private def copyPoint (w : OrdinaryGramWitness (K := K) e y) (h : y = z) :
    OrdinaryGramWitness (K := K) e z :=
  { w with point_eq := w.point_eq.trans h }

private def ofGround (R : Type) [CommRing R] [Algebra k R] (x : Bˣ)
    (hx : Commute (s.leftGram x) (s.underlyingUnit g))
    (a : (FixedAlgebra k K R)ˣ)
    (ha : gramFixedUnits e a = (s.baseChange R).leftGram (extendUnit R x)) :
    OrdinaryGramWitness (K := K) e (s.diagonalPoints R (s.conjugateByWithGram g x hx)) where
  conjugator := extendUnit R x
  commutes := by
    change Commute ((s.baseChange R).leftGram (extendUnit R x))
      (extendUnit R (s.underlyingUnit g))
    rw [s.leftGram_extendUnit]
    exact hx.map (Units.map
      (Algebra.TensorProduct.includeRight : B →ₐ[k] R ⊗[k] B).toMonoidHom)
  point_eq := (s.diagonalPoints_conjugateByWithGram R g x hx).symm
  parameter := a
  gram_eq := ha

private def map (w : OrdinaryGramWitness (K := K) e y) (f : R →ₐ[k] S) :
    OrdinaryGramWitness (K := K) e (s.pointsMap f y) where
  conjugator := coefficientUnits f w.conjugator
  commutes := by
    rw [← coefficientUnits_leftGram]
    have h : coefficientUnits f ((s.baseChange R).underlyingUnit (s.diagonalPoints R g)) =
        (s.baseChange S).underlyingUnit (s.diagonalPoints S g) :=
      congrArg ((s.baseChange S).underlyingUnit) (s.pointsMap_diagonalPoints f g)
    rw [← h]
    exact w.commutes.map (coefficientUnits f)
  point_eq := by
    apply Subtype.ext
    apply Prod.ext
    · change (coefficientUnits f w.conjugator)⁻¹ *
          (s.baseChange S).underlyingUnit (s.diagonalPoints S g) * coefficientUnits f w.conjugator =
        coefficientUnits f ((s.baseChange R).underlyingUnit y)
      have hg := congrArg ((s.baseChange S).underlyingUnit) (s.pointsMap_diagonalPoints f g)
      change coefficientUnits f ((s.baseChange R).underlyingUnit (s.diagonalPoints R g)) = _ at hg
      rw [← hg, ← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul]
      have h := congrArg (fun q => coefficientUnits f ((s.baseChange R).underlyingUnit q)) w.point_eq
      exact h
    · change (s.baseChange S).multiplier (s.diagonalPoints S g) =
        Units.map f.toMonoidHom ((s.baseChange R).multiplier y)
      have hy := congrArg ((s.baseChange R).multiplier) w.point_eq
      change (s.baseChange R).multiplier (s.diagonalPoints R g) = (s.baseChange R).multiplier y at hy
      rw [← hy]
      exact congrArg ((s.baseChange S).multiplier) (s.pointsMap_diagonalPoints f g).symm
  parameter := Units.map (fixedMap K f).toMonoidHom w.parameter
  gram_eq := by
    rw [← gramFixedUnits_naturality, w.gram_eq]
    exact coefficientUnits_leftGram f s w.conjugator

variable [FiniteDimensional K P]

/-- The class of the Gram parameter modulo norms and similitude scalars. -/
def coordinate (w : OrdinaryGramWitness (K := K) e y) : NormQuotient k K P R :=
  QuotientGroup.mk w.parameter

variable [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P]

/-- Equality of Gram coordinates is equivalent to conjugacy of the points. -/
theorem isConj_iff (w : OrdinaryGramWitness (K := K) e y) (v : OrdinaryGramWitness (K := K) e z)
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val) :
    IsConj y z ↔ w.coordinate = v.coordinate := by
  have h := isConj_gram_iff_normQuotient e hn w.commutes v.commutes w.gram_eq v.gram_eq
  rw [w.point_eq, v.point_eq] at h
  exact h.trans eq_comm

end OrdinaryGramWitness

end GramWitness

end SimilitudeTorus

open SimilitudeTorus

section Ordinary

variable {k M L B K P : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  [Field K] [NumberField K] [Field P] [NumberField P]
  [Algebra k K] [Algebra K P] [Algebra M P] [Algebra k P]
  [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsQuadraticExtension K P]
  [FiniteDimensional k K] [FiniteDimensional K P]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "eK" => affinePointsEquiv D.basis s (CommAlgCat.of k k)
local notation "eA" => affinePointsEquiv D.basis s (CommAlgCat.of k (Adeles k))
local notation "X" => normOneSubgroup k G
local notation "Γ" => rationalNormOneSubgroup k G
local notation "θ" => MonoidHom.id X
local notation "p[" g "]" => fun x : X => IsSimilitudeAdelicStableClass g x.val

variable {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  (C : SimilitudeRegularCentralizerFields D K P g)

local notation "W" => OrdinaryGramWitness (K := K) C.centralizer
local notation "cAlg" => C.centralizer
local notation "er" => normQuotientEquivRational k K P
local notation "ea" => normQuotientEquivAdelic k K P

private theorem isConj_iff_twistedConjugate_id {A : Type} [Group A] {x y : A} :
    IsConj x y ↔ IsTwistedConjugate ⊤ (MonoidHom.id A) x y := by
  rw [_root_.isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c⁻¹, Subgroup.mem_top _, by simpa only [inv_inv, MonoidHom.id_apply] using hc⟩
  · rintro ⟨c, _, hc⟩
    exact ⟨c⁻¹, by simpa only [inv_inv, MonoidHom.id_apply] using hc⟩

private theorem isConj_eA_iff {x y : X} :
    IsConj (eA x.val) (eA y.val) ↔ IsTwistedConjugate ⊤ θ x y := by
  rw [← isConj_iff_twistedConjugate_id, isConj_normOne_iff D]
  refine ⟨?_, (eA).toMonoidHom.map_isConj⟩
  intro h
  have h' := (eA).symm.toMonoidHom.map_isConj h
  change IsConj ((eA).symm (eA x.val)) ((eA).symm (eA y.val)) at h'
  simpa only [MulEquiv.symm_apply_apply] using h'

private theorem isConj_eK_iff {x y : RationalGroupPoints k G} :
    IsConj (eK x) (eK y) ↔
      IsTwistedConjugate Γ θ (rationalNormOne k G x) (rationalNormOne k G y) := by
  rw [rationalNormOne_conjugate_iff, _root_.isConj_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨((eK).symm w)⁻¹, (eK).injective ?_⟩
    simpa only [_root_.map_mul, _root_.map_inv, inv_inv, MulEquiv.apply_symm_apply] using hw
  · rintro ⟨w, hw⟩
    refine ⟨(eK w)⁻¹, ?_⟩
    simpa only [_root_.map_mul, _root_.map_inv, inv_inv] using congrArg eK hw

private abbrev principalPoint (x : {x : X // x ∈ Γ ∧ p[g] x}) : RationalGroupPoints k G :=
  x.property.1.choose

private theorem rationalNormOne_principalPoint (x : {x : X // x ∈ Γ ∧ p[g] x}) :
    rationalNormOne k G (principalPoint D x) = x.val :=
  x.property.1.choose_spec

omit [NumberField P] [IsScalarTower k M P] [FiniteDimensional k K] [FiniteDimensional K P] in
private theorem exists_adelicOrdinaryGram (x : {x : X // p[g] x}) :
    Nonempty (W (eA x.val.val)) := by
  obtain ⟨w, hw, hpoint⟩ := exists_adelicGramConjugator_of_stableClass D C x.property
  obtain ⟨a, ha⟩ := exists_gramFixedParameter cAlg C.involutionNorm w hw
  exact ⟨⟨w, hw, hpoint, a, ha⟩⟩

omit [NumberField P] [IsScalarTower k M P] [FiniteDimensional k K] [FiniteDimensional K P] in
private theorem exists_rationalOrdinaryGram (x : {x : X // x ∈ Γ ∧ p[g] x}) :
    Nonempty (W (eK (principalPoint D x))) := by
  let r := principalPoint D x
  have hval : rational k G r = x.val.val :=
    congrArg Subtype.val (rationalNormOne_principalPoint D x)
  have hx := x.property.2.2 D.v₁
  rw [← hval] at hx
  obtain ⟨w, hw, hpoint⟩ :=
    exists_rationalGramConjugator_of_stablyConjugate_atFinitePlace D.basis s D.v₁ hx
  have hw' : Commute (((s).baseChange k).leftGram (extendUnit k w))
      (extendUnit k ((s).underlyingUnit ((s).basePointsEquiv.symm (eK g)))) := by
    rw [(s).leftGram_extendUnit]
    exact hw.map (Units.map (Algebra.TensorProduct.includeRight : B →ₐ[k] k ⊗[k] B).toMonoidHom)
  obtain ⟨a, ha⟩ := exists_gramFixedParameter cAlg C.involutionNorm (extendUnit k w) hw'
  exact ⟨(OrdinaryGramWitness.ofGround k w hw a ha).copyPoint
    ((congrArg ((s).diagonalPoints k) hpoint).trans ((s).basePointsEquiv.apply_symm_apply (eK r)))⟩

private def adelicGram (x : {x : X // p[g] x}) : W (eA x.val.val) :=
  Classical.choice (exists_adelicOrdinaryGram D C x)

private def rationalGram (x : {x : X // x ∈ Γ ∧ p[g] x}) :
    W (eK (principalPoint D x)) :=
  Classical.choice (exists_rationalOrdinaryGram D C x)

private def ordinaryAdelicCoordinate :
    SimilitudeOrdinaryAdelicClasses D g → SimilitudeAdelicNormCohomology k K P :=
  Quotient.lift (fun x => ea (adelicGram D C x).coordinate) fun x y h => by
    rw [MulEquiv.apply_eq_iff_eq]
    exact ((adelicGram D C x).isConj_iff (adelicGram D C y) C.involutionNorm).mp
      ((isConj_eA_iff D).mpr h)

omit [IsScalarTower k M P] [FiniteDimensional k K] in
private theorem ordinaryAdelicCoordinate_mk (x : {x : X // p[g] x})
    (w : W (eA x.val.val)) :
    ordinaryAdelicCoordinate D C (Quotient.mk _ x) = ea w.coordinate :=
  congrArg ea (((adelicGram D C x).isConj_iff w C.involutionNorm).mp (IsConj.refl _))

private def ordinaryRationalCoordinate :
    SimilitudeRationalClasses Γ θ p[g] → SimilitudeRationalNormCohomology k K P :=
  Quotient.lift (fun x => er (rationalGram D C x).coordinate) fun x y h => by
    rw [MulEquiv.apply_eq_iff_eq]
    apply ((rationalGram D C x).isConj_iff (rationalGram D C y) C.involutionNorm).mp
    rw [isConj_eK_iff D, rationalNormOne_principalPoint, rationalNormOne_principalPoint]
    exact h

omit [NumberField P] [IsScalarTower k M P] [FiniteDimensional k K] in
private theorem ordinaryRationalCoordinate_mk (x : RationalGroupPoints k G)
    (hx : p[g] (rationalNormOne k G x)) (w : W (eK x)) :
    ordinaryRationalCoordinate D C (Quotient.mk _ ⟨rationalNormOne k G x, ⟨x, rfl⟩, hx⟩) =
      er w.coordinate := by
  let r : {r : X // r ∈ Γ ∧ p[g] r} := ⟨rationalNormOne k G x, ⟨x, rfl⟩, hx⟩
  let v := rationalGram D C r
  have hv : principalPoint D r = x :=
    rationalNormOne_injective k G (rationalNormOne_principalPoint D r)
  have hc : IsConj (eK (principalPoint D r)) (eK x) := by
    rw [hv]
  exact congrArg er ((v.isConj_iff w C.involutionNorm).mp hc)

private def localizeGram {x : RationalGroupPoints k G} (w : W (eK x)) :
    W (eA (rational k G x)) :=
  (w.map (Algebra.ofId k (Adeles k))).copyPoint
    (affinePointsEquiv_naturality D.basis s (CommAlgCat.ofHom (Algebra.ofId k (Adeles k))) x).symm

omit [NumberField K] [NumberField P] [IsScalarTower k M P] [Algebra.IsQuadraticExtension K P]
  [FiniteDimensional k K] in
private theorem localizeGram_coordinate {x : RationalGroupPoints k G} (w : W (eK x)) :
    (localizeGram D C w).coordinate = normQuotientMap (Algebra.ofId k (Adeles k)) w.coordinate :=
  rfl

set_option maxHeartbeats 600000 in
omit [NumberField P] [IsScalarTower k M P] [FiniteDimensional k K] in
private theorem exists_rationalOrdinaryGram_of_coordinate {z : AdelicGroupPoints k G}
    (w : W (eA z)) (r : NormQuotient k K P k)
    (hr : normQuotientMap (Algebra.ofId k (Adeles k)) r = w.coordinate) :
    ∃ (y : RationalGroupPoints k G) (v : W (eK y)), v.coordinate = r := by
  obtain ⟨b, rfl⟩ := Quotient.exists_rep r
  let : FiniteDimensional M B := .of_finrank_pos (D.degree ▸ pow_pos D.rank_pos 2)
  let : Algebra.IsCentral M B := D.central
  let : IsSimpleRing B := D.simple
  have hs (m : M) : (s) (algebraMap M B m) = algebraMap M B (conjugation k M m) := by
    rw [← conjugation_unique k M _ (cmConjugation_ne_one k M)]
    exact D.involution.onCenter m
  obtain ⟨u, b', hb', hgram, hu⟩ := exists_rationalGram_of_normQuotient_eq
    cAlg hs C.involutionNorm w.conjugator w.gram_eq b hr
  let x₀ := (s).conjugateByWithGram ((s).basePointsEquiv.symm (eK g)) u hu
  let y := (eK).symm ((s).diagonalPoints k x₀)
  let v := OrdinaryGramWitness.ofGround (e := cAlg) k u hu b'
    (hgram.trans ((s).leftGram_extendUnit k u).symm)
  refine ⟨y, v.copyPoint ((eK).apply_symm_apply ((s).diagonalPoints k x₀)).symm, ?_⟩
  change (QuotientGroup.mk b' : NormQuotient k K P k) = QuotientGroup.mk b
  exact hb'

set_option maxHeartbeats 800000 in
omit [IsScalarTower k M P] [FiniteDimensional k K] in
private theorem ordinaryCoordinates_realize (a : SimilitudeNormCohomologyMaps k K P M n l)
    (x : {x : X // p[g] x}) (r : SimilitudeRationalNormCohomology k K P)
    (hr : a.localization r = ea (adelicGram D C x).coordinate) :
    r ∈ Set.range (ordinaryRationalCoordinate D C) := by
  let w := adelicGram D C x
  have hl : normQuotientMap (Algebra.ofId k (Adeles k)) ((er).symm r) = w.coordinate := by
    apply (ea).injective
    rw [normQuotientMap_rational_adelic k K P a, MulEquiv.apply_symm_apply]
    exact hr
  obtain ⟨y, v, hv⟩ := exists_rationalOrdinaryGram_of_coordinate D C w ((er).symm r) hl
  let vA := localizeGram D C v
  have hcoord : vA.coordinate = w.coordinate := by
    rw [show vA.coordinate = _ from localizeGram_coordinate D C v, hv]
    exact hl
  have hconj := (isConj_eA_iff D (x := x.val) (y := rationalNormOne k G y)).mp
    ((w.isConj_iff vA C.involutionNorm).mpr hcoord.symm)
  have hy := isSimilitudeAdelicStableClass_of_conjugate g x.property hconj
  refine ⟨Quotient.mk _ ⟨rationalNormOne k G y, ⟨y, rfl⟩, hy⟩, ?_⟩
  exact (ordinaryRationalCoordinate_mk D C y hy v).trans
    ((congrArg er hv).trans ((er).apply_symm_apply r))

set_option maxHeartbeats 1000000 in
/-- Rational and adelic ordinary conjugacy classes have injective norm
coordinates. A rational coordinate above an adelic class is realized by a
rational point using the Hasse principle for its Gram. -/
def similitudeOrdinaryClassNormCoordinates (a : SimilitudeNormCohomologyMaps k K P M n l) :
    SimilitudeClassNormCoordinates a Γ θ p[g] where
  rational := ordinaryRationalCoordinate D C
  adelic := ordinaryAdelicCoordinate D C
  rational_injective := by
    intro x y
    refine Quotient.inductionOn₂ x y fun x y h => Quotient.sound ?_
    change er (rationalGram D C x).coordinate = er (rationalGram D C y).coordinate at h
    have hc := ((rationalGram D C x).isConj_iff (rationalGram D C y) C.involutionNorm).mpr
      ((er).injective h)
    rw [isConj_eK_iff D, rationalNormOne_principalPoint, rationalNormOne_principalPoint] at hc
    exact hc
  adelic_injective := by
    intro x y
    refine Quotient.inductionOn₂ x y fun x y h => Quotient.sound ?_
    change ea (adelicGram D C x).coordinate = ea (adelicGram D C y).coordinate at h
    exact (isConj_eA_iff D).mp
      (((adelicGram D C x).isConj_iff (adelicGram D C y) C.involutionNorm).mpr ((ea).injective h))
  commutes := by
    intro x
    refine Quotient.inductionOn x fun x => ?_
    let w := rationalGram D C x
    have h : rational k G (principalPoint D x) = x.val.val :=
      congrArg Subtype.val (rationalNormOne_principalPoint D x)
    let wA := (localizeGram D C w).copyPoint (congrArg eA h)
    change a.localization (er w.coordinate) = ordinaryAdelicCoordinate D C (Quotient.mk _
      ⟨x.val, x.property.2⟩)
    exact (normQuotientMap_rational_adelic k K P a w.coordinate).symm.trans
      (ordinaryAdelicCoordinate_mk D C ⟨x.val, x.property.2⟩ wA).symm
  realize := by
    intro q r
    exact Quotient.inductionOn q fun x hr => ordinaryCoordinates_realize D C a x r hr

set_option maxHeartbeats 800000 in
include C in
/-- Every ordinary adelic class in the stable fibre has as many rational
lifts as there are elements in the localization kernel. -/
theorem similitudeOrdinaryRationalLifts_count (a : SimilitudeNormCohomologyMaps k K P M n l)
    (x : X) (hx : p[g] x) :
    Nonempty (SimilitudeRationalLifts Γ θ x ≃ Fin (Nat.card a.localization.ker)) := by
  let w := adelicGram D C ⟨x, hx⟩
  have ho : normObstructionQuotient k K P
      ((similitudeOrdinaryClassNormCoordinates D C a).adelic (Quotient.mk _ ⟨x, hx⟩)) = 1 := by
    change normObstructionQuotient k K P (ordinaryAdelicCoordinate D C (Quotient.mk _ ⟨x, hx⟩)) = 1
    rw [ordinaryAdelicCoordinate_mk D C ⟨x, hx⟩ w]
    exact normObstructionQuotient_eq_one_of_ordinaryGram D C a w.conjugator w.parameter w.gram_eq
  have h := (similitudeOrdinaryClassNormCoordinates D C a).rationalLifts_count x hx
    (fun h => isSimilitudeAdelicStableClass_of_conjugate g hx h)
  rw [ite_eq_left ho] at h
  exact h

/-- The ordinary fibre count in terms of the centralizer norm quotients. -/
theorem similitudeOrdinaryLiftCount (a : SimilitudeNormCohomologyMaps k K P M n l) :
    SimilitudeOrdinaryLiftCount D C a :=
  similitudeOrdinaryRationalLifts_count D C a

end Ordinary

end Langlands.BaseChange.Unitary
