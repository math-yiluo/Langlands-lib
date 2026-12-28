import Langlands.Endoscopy.Nonstandard.UnitRealizationMasses
import Langlands.Endoscopy.LieKernel.DiscriminantRatioProof
import Langlands.Representation.Jacquet.SlopeDiscriminant
import Langlands.Endoscopy.Weighted.RegularToralStabilizerProof
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.Endoscopy.Weighted.TorusPositiveProof

/-! # Positive masses of matched centralizers: finiteness and the discriminant comparison -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory Filter
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie
  Weighted.RationalLie _root_.Topology

section Units

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A natural number prime to the residue characteristic has absolute value one. -/
theorem natCast_abs_eq_one {n : ℕ} (hn : ¬ ringChar 𝓀[F] ∣ n) :
    LocalField.residueNormalizedAbsoluteValue F (n : F) = 1 := by
  have hres : IsLocalRing.residue ↥𝒪[F] (n : ↥𝒪[F]) ≠ 0 := by
    rw [map_natCast, Ne, CharP.cast_eq_zero_iff 𝓀[F] (ringChar 𝓀[F])]
    exact hn
  have hu : IsUnit (n : ↥𝒪[F]) := by
    by_contra h
    exact hres ((IsLocalRing.residue_eq_zero_iff _).mpr h)
  have hv : ValuativeRel.valuation F (n : F) = 1 := by
    have := ((Valuation.integer.integers (ValuativeRel.valuation F)).isUnit_iff_valuation_eq_one
      (x := (n : ↥𝒪[F]))).mp hu
    simpa using this
  rw [Langlands.Jacquet.residueNormalizedAbsoluteValue_eq_of_valuation_eq (y := 1)
    (by rw [hv, map_one]), map_one]

/-- A rational `p`-unit has absolute value one. -/
theorem ratCast_abs_eq_one {q : ℚ} (hq : RatPrimeUnit (ringChar 𝓀[F]) q) :
    LocalField.residueNormalizedAbsoluteValue F (q : F) = 1 := by
  have hnum : LocalField.residueNormalizedAbsoluteValue F (q.num : F) = 1 := by
    rcases Int.natAbs_eq q.num with h | h
    · rw [h, Int.cast_natCast, natCast_abs_eq_one hq.1]
    · rw [h, Int.cast_neg, Int.cast_natCast, AbsoluteValue.map_neg, natCast_abs_eq_one hq.1]
  rw [Rat.cast_def, map_div₀, hnum, natCast_abs_eq_one hq.2, div_one]

end Units

section Masses

attribute [local instance] pointTopology pointMeasurable
attribute [local instance high] Nonstandard.quotientMeasurable

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]

/-- At a rational point of a regular toral class, the positive part of the
stabilizer has finite positive mass for every Haar measure of the stabilizer. -/
theorem positiveStabilizer_mass {A : DiagramPinned F K} {dg : AmbientHaar A}
    {X : ToralPoint A.datum K} (hX : ToralRegular X) {Y : A.lie}
    (hY : Y ∈ stableToralClass A.pin X) (m : OrbitMeasures dg Y) :
    0 < m.dt (positiveStabilizer A Y) ∧ m.dt (positiveStabilizer A Y) < ⊤ := by
  obtain ⟨T, j, hj, hrep⟩ := (regularToralStabilizer A.pin X hX Y hY).1
  have hT : IsTorus T.toGrp := hj.1
  have : IsAffine T.X.left := hT.isMultiplicativeType.isAffine
  have : IsAffine A.group.X.left := isAffine_of_isAffineHom A.group.X.hom
  obtain ⟨f, -⟩ := (RationalLie.stabilizerStatement A.group Y).2 j hj.2.1 hrep
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  obtain ⟨ho, hp, -⟩ := torusPositive_properties T hT
  let P := torusPositive T hT
  have hc : IsCompact (P : Set (rationalPoints T.toGrp)) :=
    isCompact_iff_compactSpace.mpr hp.compactSpace
  have heq : positiveStabilizer A Y = f.symm ⁻¹' (P : Set (rationalPoints T.toGrp)) := by
    ext x
    change Tendsto (fun n : ℕ => x ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ => f.symm x ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1)
    constructor
    · intro h
      simpa only [Function.comp_def, map_pow, map_one] using
        ((show Continuous f.symm from f.symm.continuous).tendsto 1).comp h
    · intro h
      simpa only [Function.comp_def, map_pow, map_one, ContinuousMulEquiv.apply_symm_apply] using
        ((show Continuous f from f.continuous).tendsto 1).comp h
  have hu : IsOpen (positiveStabilizer A Y) := by
    rw [heq]
    exact ho.preimage f.symm.continuous
  have hk : IsCompact (positiveStabilizer A Y) := by
    rw [heq]
    exact f.symm.toHomeomorph.isCompact_preimage.mpr hc
  have hn : (positiveStabilizer A Y).Nonempty :=
    ⟨1, by rw [heq]; show f.symm 1 ∈ P; rw [map_one]; exact P.one_mem⟩
  have := m.haar
  exact ⟨hu.measure_pos m.dt hn, hk.measure_lt_top⟩

end Masses

/-- The positive masses give the matched positive normalization. -/
theorem matchedPositiveReduction : MatchedPositiveReductionStatement := by
  intro hMass n
  obtain ⟨N, hN⟩ := hMass n
  refine ⟨N, ?_⟩
  intro F K _ _ _ _ _ _ _ _ _ A B T hA hB hp hb dg dh X hX D E hDE i k
  have he := hN T hA hB hp hb dg dh X hX D E hDE i k
  obtain ⟨hm, ht⟩ := positiveStabilizer_mass hX (D.reps.mem i) (D.measures i)
  obtain ⟨-, hδ⟩ := LieKernel.discriminantRatio T.toLeviTriple
  obtain ⟨-, hpos, hfac⟩ := hδ X hX (D.point i) (D.reps.mem i) (E.point k) (E.reps.mem k)
  refine ⟨hpos, ?_, hm, ht, he⟩
  rw [hfac]
  convert one_mul _
  rw [map_prod, Finset.prod_eq_one fun j _ => ratCast_abs_eq_one (hb j).2, Real.sqrt_one]

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization
