import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupport
import Langlands.Covering.KazhdanPatterson.KPMultisegmentPrecedenceOrder
import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality

/-! # Scalar values on the small centre separate weak classes of segment members

Weakly equivalent irreducible genuine representations have the same scalar at the lift of
`a ^ n I` (`scalarPowerClassValue_eq_of_weakEquivalence`), so equal weak classes `[π] = [π']`
give equal scalar values (`scalarPowerClassValue_eq_of_kpWeakClassOf_eq`). For the twist of the
base of a cuspidal segment at natural offset `i` (integer coordinate `start + i`; the offsets
`i < Δ.val.length` enumerate the segment members, and larger offsets continue the same twist
formula beyond the endpoint), the norm of the scalar at the lift of `a ^ n I`, for a field unit
`a` with `|a| < 1`, is a strictly decreasing function of the coordinate (at `a = 1` it is
constant; the proofs below take `a` to be a uniformizer). Hence, for two presentations with the same base isomorphism class, rank and
reducibility exponent, offsets whose weak classes (`KPCuspidalSegment.memberWeakClass`) agree
have equal coordinates `start + i` (`KPCuspidalSegment.start_add_eq_of_memberWeakClass_eq`), and
within one presentation distinct offsets have distinct weak classes
(`KPCuspidalSegment.eq_of_memberWeakClass_eq`).
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Irreducible genuine representations with the same weak class have the same scalar at the
lift of `a ^ n I`. -/
theorem scalarPowerClassValue_eq_of_kpWeakClassOf_eq
    (hexp : ∀ a : rootsOfUnity n F, a ^ n = 1) {s t : ℕ}
    {π : KPGenuineSmoothRep.{u, u} ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε}
    {π' : KPGenuineSmoothRep.{u, u} ((K t).pointwiseMul (determinantTwist H c)) (D t).topology ε}
    (hπ : letI := (D s).topology; π.obj.IsIrreducible)
    (hπ' : letI := (D t).topology; π'.obj.IsIrreducible)
    (h : kpWeakClassOf hn K H c D ε π hπ = kpWeakClassOf hn K H c D ε π' hπ') (a : Fˣ) :
    (letI := (D s).topology;
      scalarPowerClassValue (fun r => (K r).pointwiseMul (determinantTwist H c)) D n a
        ⟨s, π.obj.isoClass⟩) =
      (letI := (D t).topology;
        scalarPowerClassValue (fun r => (K r).pointwiseMul (determinantTwist H c)) D n a
          ⟨t, π'.obj.isoClass⟩) := by
  obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.mp h
  have hw := Quotient.exact (eq_of_heq hq)
  exact scalarPowerClassValue_eq_of_weakEquivalence _ D n hexp ε hn a π π' hπ hw


/-- The weak class of the twist `Δ.val.member i` of the base of a cuspidal segment `Δ` at natural
offset `i`, with integer coordinate `start + i`. For `i < Δ.val.length` this is the weak class
of a member of the segment; larger offsets continue the same twist formula beyond the
endpoint. -/
def KPCuspidalSegment.memberWeakClass (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (i : ℕ) :
    KPWeakClass hn K H c D ε :=
  kpWeakClassOf hn K H c D ε (Δ.val.member i)
    (KPSegment.member_isIrreducible Δ.val i Δ.property.1.1)

/-- Twists at natural offsets of the bases of two cuspidal segments
(`KPCuspidalSegment.memberWeakClass`) with the same weak class have the same scalar at the lift
of `a ^ n I`. -/
theorem KPCuspidalSegment.memberScalarValue_eq_of_memberWeakClass_eq
    (Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε) {i j : ℕ}
    (h : Δ.memberWeakClass i = Δ'.memberWeakClass j) (a : Fˣ) :
    scalarPowerClassValue (fun r => (K r).pointwiseMul (determinantTwist H c)) D n a
        (Δ.memberClass i) =
      scalarPowerClassValue (fun r => (K r).pointwiseMul (determinantTwist H c)) D n a
        (Δ'.memberClass j) :=
  scalarPowerClassValue_eq_of_kpWeakClassOf_eq hA _ _ h a

omit [NeZero n] in
/-- The norm of the scalar of the lift of `a ^ n I` along the cuspidal line of a segment depends
only on the base class, the rank and the reducibility exponent. -/
theorem KPCuspidalSegment.scalarNorm_congr
    {Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hb : Δ.baseClass = Δ'.baseClass)
    (hr : Δ.val.rank = Δ'.val.rank) (he : Δ.val.exponent = Δ'.val.exponent) (a : Fˣ) (t : ℝ) :
    ‖scalarPowerClassValue (fun r => (K r).pointwiseMul (determinantTwist H c)) D n a
        Δ.baseClass‖ *
      ((LocalField.residueNormalizedAbsoluteValue F (a : F)) ^ (n * Δ.val.rank)) ^
        (Δ.val.exponent * t) =
    ‖scalarPowerClassValue (fun r => (K r).pointwiseMul (determinantTwist H c)) D n a
        Δ'.baseClass‖ *
      ((LocalField.residueNormalizedAbsoluteValue F (a : F)) ^ (n * Δ'.val.rank)) ^
        (Δ'.val.exponent * t) := by
  rw [hb, hr, he]

/-- Twists at natural offsets of the bases of two cuspidal segments with the same weak class
have scalars of the same norm. -/
theorem KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq
    {Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε} {i j : ℕ}
    (h : Δ.memberWeakClass i = Δ'.memberWeakClass j) (a : Fˣ) :
    ‖scalarPowerClassValue (fun r => (K r).pointwiseMul (determinantTwist H c)) D n a
        (Δ.memberClass i)‖ =
      ‖scalarPowerClassValue (fun r => (K r).pointwiseMul (determinantTwist H c)) D n a
        (Δ'.memberClass j)‖ :=
  congrArg norm (Δ.memberScalarValue_eq_of_memberWeakClass_eq Δ' h a)

/-- Let `Δ` and `Δ'` be cuspidal segments with the same base class, rank and reducibility
exponent. If the twist of the base of `Δ` at natural offset `i` and that of `Δ'` at natural offset
`j` have the same weak class, they have the same coordinate on the cuspidal line:
`start Δ + i = start Δ' + j`, here as an equation of real numbers. -/
theorem KPCuspidalSegment.cast_start_add_eq_of_memberWeakClass_eq
    {Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hb : Δ.baseClass = Δ'.baseClass)
    (hr : Δ.val.rank = Δ'.val.rank) (he : Δ.val.exponent = Δ'.val.exponent) {i j : ℕ}
    (h : Δ.memberWeakClass i = Δ'.memberWeakClass j) :
    (Δ.val.start : ℝ) + (i : ℝ) = (Δ'.val.start : ℝ) + (j : ℝ) := by
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  refine (Δ.scalarNorm_strictAnti a ha).injective ?_
  refine ((KPCuspidalSegment.norm_memberScalarValue a Δ i).symm.trans ?_)
  refine (KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq h a).trans ?_
  refine (KPCuspidalSegment.norm_memberScalarValue a Δ' j).trans ?_
  exact (KPCuspidalSegment.scalarNorm_congr hb hr he a _).symm

/-- Let `Δ` and `Δ'` be cuspidal segments with the same base class, rank and reducibility
exponent. If the twist of the base of `Δ` at natural offset `i` and that of `Δ'` at natural offset
`j` have the same weak class, then `start Δ + i = start Δ' + j`. -/
theorem KPCuspidalSegment.start_add_eq_of_memberWeakClass_eq
    {Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hb : Δ.baseClass = Δ'.baseClass)
    (hr : Δ.val.rank = Δ'.val.rank) (he : Δ.val.exponent = Δ'.val.exponent) {i j : ℕ}
    (h : Δ.memberWeakClass i = Δ'.memberWeakClass j) :
    Δ.val.start + (i : ℤ) = Δ'.val.start + (j : ℤ) := by
  have h' := KPCuspidalSegment.cast_start_add_eq_of_memberWeakClass_eq hb hr he h
  exact_mod_cast h'

/-- Within one cuspidal segment, twists of the base at distinct natural offsets (in particular,
members at distinct positions) have distinct weak classes. -/
theorem KPCuspidalSegment.eq_of_memberWeakClass_eq
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) {i j : ℕ}
    (h : Δ.memberWeakClass i = Δ.memberWeakClass j) :
    i = j := by
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  exact (Δ.memberScalarNorm_strictAnti a ha).injective
    (congrArg norm (Δ.memberScalarValue_eq_of_memberWeakClass_eq Δ h a))

end Langlands.KazhdanPatterson
