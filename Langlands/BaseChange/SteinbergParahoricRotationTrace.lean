import Langlands.BaseChange.AubertTrivialParahoricFixed
import Langlands.BaseChange.IwahoriRotationPowersTrace

/-! # The Steinberg traces of parahoric rotation tests -/

noncomputable section

open Matrix MeasureTheory ValuativeRel Langlands.GeneralLinear Langlands.Hecke
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u v

open Classical in
/-- The Steinberg rotation trace in rank `m + 1`. For the singleton
shape it is `(-1)^(m*k)` on the normalized `k`-th rotation coset,
and for every other parahoric it vanishes. -/
def SteinbergParahoricRotationTraceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData) (m : ℕ),
    letI := T.topology
    letI := T.valuativeRel
    haveI := T.localField
    haveI := T.generalLinearT2Space (m + 1)
    haveI := T.generalLinearLocallyCompactSpace (m + 1)
    haveI := generalLinear_totallyDisconnectedSpace F.Carrier (m + 1)
    letI : MeasurableSpace (GeneralLinear (m + 1) F.Carrier) := borel _
    haveI : BorelSpace (GeneralLinear (m + 1) F.Carrier) := ⟨rfl⟩
    ∃ (St : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (m + 1) F.Carrier))
      (hSt : IsSquareIntegrable St.representation),
      St.representation.IsIrreducible ∧
      (∀ g, IsRegularElliptic g →
        HasCharacterValue St.representation hSt.isAdmissible g ((-1 : ℂ) ^ m)) ∧
      ∀ (π : 𝒪[F.Carrier]) (hπ : Irreducible π)
        (μ : Measure (GeneralLinear (m + 1) F.Carrier)) [μ.IsHaarMeasure]
        (B : BlockShape (m + 1)) (k : ℤ),
        Character.distribution μ St.representation hSt.isAdmissible
          (normalizedRotationTest hπ B μ k) =
          if B = BlockShape.singletons (m + 1) then (-1 : ℂ) ^ ((m : ℤ) * k) else 0

/-- Use the elliptic character to fix the basic rotation scalar and
the Aubert identity to compute the parahoric dimensions. -/
theorem steinbergParahoricRotationTrace : SteinbergParahoricRotationTraceStatement.{u, v} := by
  classical
  intro p _ F T m
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let := T.generalLinearT2Space (m + 1)
  let := T.generalLinearLocallyCompactSpace (m + 1)
  let := generalLinear_totallyDisconnectedSpace F.Carrier (m + 1)
  let : MeasurableSpace (GeneralLinear (m + 1) F.Carrier) := borel _
  let : BorelSpace (GeneralLinear (m + 1) F.Carrier) := ⟨rfl⟩
  obtain ⟨St, hSt, hirr, hchar, A, hA, hStfin, htriv, hline, hK⟩ :=
    padicSteinbergAubertWitness.{u, v} F T (m + 1) (Nat.succ_pos m)
  simp only [Nat.add_sub_cancel] at hchar
  refine ⟨St, hSt, hirr, hchar, ?_⟩
  intro π hπ μ _ B k
  let I := BlockShape.singletons (m + 1)
  let f := normalizedRotationTest hπ I μ 1
  let Θ := Character.distribution μ St.representation hSt.isAdmissible
  have hbasic : Θ f = (-1 : ℂ) ^ m := by
    have htrace : Θ f = (((-1 : ℂ) ^ m) • Distribution.ofMeasure μ) f := by
      apply eq_of_hasLocalValue_of_support μ _ _ f
      intro x hx
      let j := (iwahoriRotation hπ m)⁻¹ * x
      have hj : j ∈ J0 F.Carrier (blkOf I) := by
        by_contra h
        apply hx
        rw [normalizedRotationTest_apply, SubfieldOrbitalDescent.rotationCosetIndicator,
          zpow_one, ite_eq_right h, mul_zero]
      obtain ⟨_, _, _, hell⟩ := iwahoriRotationElliptic F.Carrier π hπ m j hj
      have hxell : IsRegularElliptic x := by simpa only [j, mul_inv_cancel_left] using hell
      exact ⟨_, hchar x hxell μ, Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => rfl⟩
    change Θ f = (-1 : ℂ) ^ m * ∫ x, f x ∂μ at htrace
    rw [integral_normalizedRotationTest, mul_one] at htrace
    exact htrace
  have hfix := aubertTrivialParahoricFixed.{u, v} p F T (m + 1) (Nat.succ_pos m)
    π hπ A St hA hStfin htriv hline hK
  have hone : Module.finrank ℂ (fixedVectors St.representation (rotationParahoric hπ I).toSubgroup) =
      1 := by
    have h := hfix I
    change Module.finrank ℂ (fixedVectors St.representation (rotationParahoric hπ I).toSubgroup) =
      if I = I then 1 else 0 at h
    rw [ite_eq_left (rfl : I = I)] at h
    exact h
  have hzero (C : BlockShape (m + 1)) (hC : C ≠ I) :
      Module.finrank ℂ (fixedVectors St.representation (rotationParahoric hπ C).toSubgroup) = 0 := by
    have h := hfix C
    change Module.finrank ℂ (fixedVectors St.representation (rotationParahoric hπ C).toSubgroup) =
      if C = I then 1 else 0 at h
    simpa only [ite_eq_right hC] using h
  have h := iwahoriRotationPowersTrace.{u, max u v} F.Carrier m π hπ St
    St.representation hSt.isAdmissible μ hone hzero B k
  change Θ (normalizedRotationTest hπ B μ k) = if B = I then (Θ f) ^ k else 0 at h
  rw [hbasic] at h
  simpa only [← zpow_natCast, ← _root_.zpow_mul] using h

end Langlands.BaseChange
