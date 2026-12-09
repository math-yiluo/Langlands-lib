import Langlands.BaseChange.Unitary.KottwitzUnitOrbitalIntegralStatement
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! The orbit indexing and mass formula for a unit indicator. -/

noncomputable section

namespace Langlands.BaseChange.Unitary

open Langlands.QuotientIntegration Langlands.TraceFormula
open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

universe u v

variable {H : Type u} [Group H] (θ : H →* H) (δ : H)

/-- The fixed-coset point represented by an element whose twisted conjugate lies in the level. -/
def fixedCosetOfRep (K : Subgroup H) (x : H) (hx : twistedConj θ x δ ∈ K) :
    twistedFixedCosets θ δ K := ⟨QuotientGroup.mk x, ⟨x, rfl, hx⟩⟩

@[simp] theorem fixedCosetOfRep_val (K : Subgroup H) (x : H) (hx : twistedConj θ x δ ∈ K) :
    (fixedCosetOfRep θ δ K x hx).val = QuotientGroup.mk x := rfl

/-- The stabilizer of a represented fixed coset is cut out by conjugation into the level. -/
theorem smul_fixes_fixedCosetOfRep_iff (K : Subgroup H) (x : H) (hx : twistedConj θ x δ ∈ K)
    (h : twistedCentralizer θ δ) :
    h • fixedCosetOfRep θ δ K x hx = fixedCosetOfRep θ δ K x hx ↔ x⁻¹ * (h : H) * x ∈ K := by
  rw [Subtype.ext_iff]
  change (QuotientGroup.mk ((h : H) * x) : H ⧸ K) = QuotientGroup.mk x ↔ _
  rw [eq_comm, QuotientGroup.eq, ← mul_assoc]

private theorem orbitRel_fixedCosetOfRep_iff (K : Subgroup H) (x y : H)
    (hx : twistedConj θ x δ ∈ K) (hy : twistedConj θ y δ ∈ K) :
    MulAction.orbitRel (twistedCentralizer θ δ) (twistedFixedCosets θ δ K)
      (fixedCosetOfRep θ δ K x hx) (fixedCosetOfRep θ δ K y hy) ↔
    DoubleCoset.mk (twistedCentralizer θ δ) K x = DoubleCoset.mk (twistedCentralizer θ δ) K y := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨h, hh⟩
    have he : (QuotientGroup.mk ((h : H) * y) : H ⧸ K) = QuotientGroup.mk x :=
      congrArg Subtype.val hh
    symm
    exact DoubleCoset.eq.mpr ⟨h, h.property, ((h : H) * y)⁻¹ * x,
      QuotientGroup.eq.mp he, by group⟩
  · intro h
    obtain ⟨c, hc, k, hk, rfl⟩ := DoubleCoset.eq.mp h.symm
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    exact (QuotientGroup.mk_mul_of_mem (c * y) hk).symm

section DoubleCosets

variable [TopologicalSpace H] (K : OpenSubgroup H)

/-- The contributing double cosets are precisely the orbits of the twisted centralizer
on the fixed cosets. -/
def unitDoubleCosetsEquiv (hθ : ∀ k ∈ K, θ k ∈ K) :
    compactOpenTwistedDoubleCosets θ δ K ≃
      Quotient (MulAction.orbitRel (twistedCentralizer θ δ) (twistedFixedCosets θ δ K.toSubgroup)) := by
  let f (d : compactOpenTwistedDoubleCosets θ δ K) :=
    Quotient.mk (MulAction.orbitRel (twistedCentralizer θ δ) (twistedFixedCosets θ δ K.toSubgroup))
      (fixedCosetOfRep θ δ K.toSubgroup d.val.out d.property)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    have he := (orbitRel_fixedCosetOfRep_iff θ δ K.toSubgroup _ _ x.property y.property).mp
      (Quotient.exact h)
    simpa only [DoubleCoset.out_eq'] using he
  · intro q
    refine Quotient.inductionOn q fun x => ?_
    obtain ⟨y, hy, hy'⟩ := x.property
    let d := DoubleCoset.mk (twistedCentralizer θ δ) K.toSubgroup y
    let d' : compactOpenTwistedDoubleCosets θ δ K :=
      ⟨d, (compactOpenTwistedDoubleCosets_mk_iff θ δ K hθ y).mpr hy'⟩
    have he : fixedCosetOfRep θ δ K.toSubgroup y hy' = x := Subtype.ext hy
    refine ⟨d', ?_⟩
    rw [← he]
    apply Quotient.sound
    exact (orbitRel_fixedCosetOfRep_iff θ δ K.toSubgroup _ _ d'.property hy').mpr
      (DoubleCoset.out_eq' d)

theorem unitDoubleCosetsEquiv_apply (hθ : ∀ k ∈ K, θ k ∈ K)
    (d : compactOpenTwistedDoubleCosets θ δ K) :
    unitDoubleCosetsEquiv θ δ K hθ d =
      Quotient.mk _ (fixedCosetOfRep θ δ K.toSubgroup d.val.out d.property) := rfl

theorem unitDoubleCosetsEquiv_rep (hθ : ∀ k ∈ K, θ k ∈ K) (y : H) (hy : twistedConj θ y δ ∈ K) :
    unitDoubleCosetsEquiv θ δ K hθ
      ⟨DoubleCoset.mk (twistedCentralizer θ δ) K.toSubgroup y,
        (compactOpenTwistedDoubleCosets_mk_iff θ δ K hθ y).mpr hy⟩ =
      Quotient.mk _ (fixedCosetOfRep θ δ K.toSubgroup y hy) := by
  refine (unitDoubleCosetsEquiv_apply θ δ K hθ _).trans (Quotient.sound ?_)
  exact (orbitRel_fixedCosetOfRep_iff θ δ K.toSubgroup _ _ _ hy).mpr (DoubleCoset.out_eq' _)

end DoubleCosets

/-- An equivariant bijection for a surjective change of acting group gives a bijection on orbits. -/
def equivOrbitQuotients {P : Type*} {Q : Type*} [Group P] [Group Q]
    {X : Type*} {Y : Type*} [MulAction P X] [MulAction Q Y]
    (e : X ≃ Y) (f : P ≃* Q) (h : ∀ p x, e (p • x) = f p • e x) :
    Quotient (MulAction.orbitRel P X) ≃ Quotient (MulAction.orbitRel Q Y) :=
  Quotient.congr e fun x y => by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨f p, (h p y).symm.trans (congrArg e hp)⟩
    · rintro ⟨q, hq⟩
      obtain ⟨p, rfl⟩ := f.surjective q
      exact ⟨p, e.injective ((h p y).trans hq)⟩

@[simp] theorem equivOrbitQuotients_mk {P : Type*} {Q : Type*} [Group P] [Group Q]
    {X : Type*} {Y : Type*} [MulAction P X] [MulAction Q Y]
    (e : X ≃ Y) (f : P ≃* Q) (h : ∀ p x, e (p • x) = f p • e x) (x : X) :
    equivOrbitQuotients e f h (Quotient.mk _ x) = Quotient.mk _ (e x) := rfl

section Measure

variable [TopologicalSpace H] (K : OpenSubgroup H)
variable [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]

/-- The unit indicator is zero on the whole orbit space if no fixed coset exists. -/
theorem unitVanishing_of_no_fixedCosets : unitVanishing θ δ K := by
  intro h
  have hz : twistedOrbitFunction θ δ ((K : Set H).indicator (fun _ => (1 : ℂ))) = 0 := by
    ext q
    refine Quotient.inductionOn q fun x => ?_
    rw [twistedOrbitFunction_mk, Set.indicator_of_notMem]
    · rfl
    · intro hx
      exact h ⟨fixedCosetOfRep θ δ K.toSubgroup x hx⟩
  refine ⟨hz, fun ν => ?_⟩
  rw [twistedOrbitalIntegral, hz]
  exact integral_zero _ _

variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
variable [MeasurableSpace H] [BorelSpace H]
variable [MeasurableSpace (twistedCentralizer θ δ)] [BorelSpace (twistedCentralizer θ δ)]
variable [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]

set_option linter.overlappingInstances false in
/-- The normalized quotient mass of a represented double coset is the inverse
Haar mass of its stabilizer in the centralizer. -/
theorem unitDoubleCoset_mass (Kc : IsCompact (K : Set H)) (hC : IsClosed (twistedCentralizer θ δ : Set H))
    (μ : Measure H) (m : Measure (twistedCentralizer θ δ))
    [IsHaarMeasure μ] [μ.Regular] [IsHaarMeasure m] [m.Regular] [IsMulRightInvariant m]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) (hν : IsCompatible _ μ m ν)
    (hμ : μ (K : Set H) = 1) (x : H) :
    ν (compactOpenDoubleCoset (twistedCentralizer θ δ) K
      (DoubleCoset.mk (twistedCentralizer θ δ) K.toSubgroup x)) =
    (m {h : twistedCentralizer θ δ | x⁻¹ * (h : H) * x ∈ K})⁻¹ := by
  simpa only [hμ, one_div] using
    IsCompatible.measure_compactOpenDoubleCoset (twistedCentralizer θ δ) μ m hC K Kc ν hν x

set_option linter.overlappingInstances false in
/-- The unit orbital integral and integrability are determined by the same orbit sum. -/
theorem unitOrbitFormula_of_compatible (hθ : ∀ k ∈ K, θ k ∈ K) (Kc : IsCompact (K : Set H))
    (hC : IsClosed (twistedCentralizer θ δ : Set H))
    (μ : Measure H) (m : Measure (twistedCentralizer θ δ))
    [IsHaarMeasure μ] [μ.Regular] [IsHaarMeasure m] [m.Regular] [IsMulRightInvariant m]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) (hν : IsCompatible _ μ m ν)
    (hμ : μ (K : Set H) = 1) : unitOrbitFormula θ δ K m ν := by
  classical
  let C := twistedCentralizer θ δ
  let J := compactOpenTwistedDoubleCosets θ δ K
  let U (d : J) := compactOpenDoubleCoset C K d.val
  let S := ⋃ d : J, U d
  let : Countable (DoubleCoset.Quotient (C : Set H) (K : Set H)) := countable_compactOpenDoubleCosets C K
  let : Countable J := by dsimp [J, compactOpenTwistedDoubleCosets]; infer_instance
  have ho (d : J) : IsOpen (U d) := isOpen_compactOpenDoubleCoset C K d.val
  have hm (d : J) : MeasurableSet (U d) := (ho d).measurableSet
  have hd : Pairwise (Disjoint on U) := fun _ _ h =>
    pairwiseDisjoint_compactOpenDoubleCoset C K (Subtype.val_injective.ne h)
  have hs : MeasurableSet S := MeasurableSet.iUnion hm
  have hind : twistedOrbitFunction θ δ ((K : Set H).indicator (fun _ => (1 : ℂ))) =
      S.indicator (fun _ => 1) := by
    funext q
    refine Quotient.inductionOn q fun x => ?_
    have hmem : leftQuotientMap C x ∈ S ↔ twistedConj θ x δ ∈ K := by
      simp only [S, Set.mem_iUnion, U, leftQuotientMap_mem_compactOpenDoubleCoset]
      constructor
      · rintro ⟨d, h⟩
        have hp := d.property
        rw [← h] at hp
        exact (compactOpenTwistedDoubleCosets_mk_iff θ δ K hθ x).mp hp
      · intro hx
        exact ⟨⟨DoubleCoset.mk C K.toSubgroup x,
          (compactOpenTwistedDoubleCosets_mk_iff θ δ K hθ x).mpr hx⟩, rfl⟩
    change ((K : Set H).indicator (fun _ => (1 : ℂ))) (twistedConj θ x δ) =
      S.indicator (fun _ => (1 : ℂ)) (leftQuotientMap C x)
    simp only [Set.indicator_apply, hmem]
    rfl
  have hmass (d : J) : ν (U d) = (m {h : C | d.val.out⁻¹ * (h : H) * d.val.out ∈ K})⁻¹ := by
    rw [show U d = compactOpenDoubleCoset C K (DoubleCoset.mk C K.toSubgroup d.val.out) by
      rw [DoubleCoset.out_eq']]
    exact unitDoubleCoset_mass θ δ K Kc hC μ m ν hν hμ _
  have hsMass : ν S = unitStabilizerSum θ δ K m := by
    rw [measure_iUnion hd hm, unitStabilizerSum]
    exact tsum_congr hmass
  have hInt : Integrable (twistedOrbitFunction θ δ ((K : Set H).indicator (fun _ => (1 : ℂ)))) ν ↔
      unitStabilizerSum θ δ K m ≠ ∞ := by
    rw [hind, integrable_indicator_iff hs, ← hsMass]
    simp [lt_top_iff_ne_top]
  refine ⟨?_, hInt, fun hfinite => hInt.mpr ?_⟩
  · rw [twistedOrbitalIntegral_compactOpen θ δ K hθ, ← hsMass, measure_iUnion hd hm]
  ·
    let : Fintype J := Fintype.ofFinite J
    rw [← hsMass, measure_iUnion hd hm, tsum_fintype, ← lt_top_iff_ne_top, ENNReal.sum_lt_top]
    intro d _
    rw [hmass, ENNReal.inv_lt_top]
    refine (isOpen_compactOpenOrbitStabilizer C K d.val.out).measure_pos m ⟨1, ?_⟩
    change d.val.out⁻¹ * (1 : H) * d.val.out ∈ K
    simp

end Measure

end Langlands.BaseChange.Unitary
