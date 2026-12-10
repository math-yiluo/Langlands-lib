import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueSegments
import Langlands.Representation.NormalizedIntertwining.DiscretePairLinkage
import Langlands.Representation.Classification.SegmentUnionIntersection
import Langlands.Representation.Classification.CuspidalIntegralTwistFreenessProof

/-!
# Alignment of the two outer residue segments

At the point of Mœglin–Waldspurger §I.6.2, the two outer discrete blocks can be
expressed in the common twist used in the residue's inducing data. The pole
condition determines the beginning of the right segment on the twist line of the
left segment. Their actual union and optional intersection are the segments of
`SpehDiscretePairResidueSegments`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Classification PadicField.TopologicalData

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- The outer right segment after removing the common twist by `s₀ + (a + 1)/2`. -/
def spehDiscreteResidueOuterRight {T : F.TopologicalData} (Δ' : T.Segment.{uV, uF})
    (a : ℕ) (s : Fin 2 → ℂ) : T.Segment.{uV, uF} :=
  complexTwistSegment T (s 1 - (s 0 + ((a : ℂ) + 1) / 2)) Δ'

variable (F)

theorem spehDiscreteResidueOuterRight_base
    (Δ Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF})
    (ρ : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (ρ' : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank))
    (hρ : (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ)
    (hρ' : (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ')
    (a : ℕ) (s : Fin 2 → ℂ) (hs : IsSpehDiscretePairPoint F Δ Δ' ρ ρ' (a + 1) s) :
    (spehDiscreteResidueOuterRight Δ' a s).base =
      Δ.base.twist ((Δ.length - Δ'.length : ℕ) : ℝ) := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let t : ℝ := ((Δ.length : ℝ) - 1) / 2
  let t' : ℝ := ((Δ'.length : ℝ) - 1) / 2
  let y : ℂ := Complex.I * ((s 0 - s 1).im : ℂ)
  let c : ℂ := s 0 + ((a : ℂ) + 1) / 2
  obtain ⟨⟨hRank, hTwist⟩, hRe⟩ := hs
  have hcenter : cuspidalComplexTwist T y (Δ.twist t).base = (Δ'.twist t').base :=
    (cuspidalDatum_eq_iff_of_isRepresentedBy T (cuspidalComplexTwist T y (Δ.twist t).base)
      (Δ'.twist t').base
      (SupercuspidalRep.twist (T.determinantComplexPower Δ.rank y)
        (T.isOpen_ker_determinantComplexPower Δ.rank y)
        (ker_determinant_le_ker_comp (n := Δ.rank) (complexPowerCharacter T y)) ρ)
      (isRepresentedBy_cuspidalComplexTwist T (Δ.twist t).base ρ hρ y) ρ' hρ').2 ⟨hRank, hTwist⟩
  have hcast : ((((a : ℝ) + 1) / 2 : ℝ) : ℂ) = ((a : ℂ) + 1) / 2 := by
    push_cast
    rfl
  have hc : c = s 0 + ((((a : ℝ) + 1) / 2 : ℝ) : ℂ) :=
    congrArg (s 0 + ·) hcast.symm
  have hparameter : s 1 - c + y = (↑|t - t'| : ℂ) := by
    rw [hc]
    apply Complex.ext
    · change (s 0).re + ((a + 1 : ℕ) : ℝ) / 2 + |t - t'| = (s 1).re at hRe
      simp only [Nat.cast_add, Nat.cast_one] at hRe
      simp [y, Complex.mul_re]
      linarith
    · simp [y, Complex.mul_im]
  change (complexTwistSegment T (s 1 - c) Δ').base = _
  rw [complexTwistSegment_base_eq T _ Δ' t', ← hcenter, cuspidalComplexTwist_add,
    hparameter, cuspidalComplexTwist_ofReal]
  change ((Δ.base.twist t).twist |t - t'|).twist (-t') = _
  rw [CuspidalDatum.twist_twist, CuspidalDatum.twist_twist]
  congr 1
  by_cases h : Δ'.length ≤ Δ.length
  · have hreal : (Δ'.length : ℝ) ≤ Δ.length := by exact_mod_cast h
    have ht : 0 ≤ t - t' := by dsimp [t, t']; linarith
    rw [abs_of_nonneg ht, Nat.cast_sub h]
    dsimp [t, t']
    ring
  · have h' : Δ.length ≤ Δ'.length := by omega
    have hreal : (Δ.length : ℝ) ≤ Δ'.length := by exact_mod_cast h'
    have ht : t - t' ≤ 0 := by dsimp [t, t']; linarith
    rw [abs_of_nonpos ht, Nat.sub_eq_zero_of_le h', Nat.cast_zero]
    ring

private theorem segment_eq_of_same_coordinates
    {T : F.TopologicalData} {L R : T.Segment.{uV, uF}} {b : T.CuspidalDatum.{uV, uF}}
    {i j : ℤ} (hL : L.HasIntegralCoordinates b i j) (hR : R.HasIntegralCoordinates b i j) :
    L = R := by
  have hbase := hL.1.trans hR.1.symm
  have hlength : L.length = R.length := by
    have := hL.2
    have := hR.2
    omega
  cases L
  cases R
  rw [Segment.mk.injEq]
  exact ⟨hbase, hlength⟩

/-- In the common twist, the outer left segment precedes the outer right segment.
The segments prescribed for the residue are their actual union and intersection. -/
theorem spehDiscreteResidueOuterSegments
    (Δ Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF})
    (ρ : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ.rank))
    (ρ' : letI := F.canonicalTopologicalData.topology
      SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := Δ'.rank))
    (hρ : (Δ.twist (((Δ.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ)
    (hρ' : (Δ'.twist (((Δ'.length : ℝ) - 1) / 2)).base.IsRepresentedBy ρ')
    (a : ℕ) (s : Fin 2 → ℂ) (hs : IsSpehDiscretePairPoint F Δ Δ' ρ ρ' (a + 1) s)
    (hle : a + 1 ≤ min Δ.length Δ'.length) :
    let T := F.canonicalTopologicalData
    let L := complexTwistSegment T (-((a : ℂ) + 1)) Δ
    let R := spehDiscreteResidueOuterRight Δ' a s
    let U := spehDiscreteResidueUnion Δ Δ' a
    L.Precedes R ∧
      (min Δ.length Δ'.length = a + 1 → L.IsUnionIntersectionReplacement R U none) ∧
      (∀ hlt : a + 1 < min Δ.length Δ'.length,
        L.IsUnionIntersectionReplacement R U (some (spehDiscreteResidueIntersection Δ Δ' a hlt))) := by
  dsimp only
  let T := F.canonicalTopologicalData
  let L := complexTwistSegment T (-((a : ℂ) + 1)) Δ
  let R := spehDiscreteResidueOuterRight Δ' a s
  let U := spehDiscreteResidueUnion Δ Δ' a
  let k : ℤ := (a : ℤ) + 1
  let i : ℤ := ((Δ.length - Δ'.length : ℕ) : ℤ)
  let b : ℤ := -k + (Δ.length : ℤ) - 1
  let d : ℤ := (max Δ.length Δ'.length : ℕ) - 1
  change L.Precedes R ∧
    (min Δ.length Δ'.length = a + 1 → L.IsUnionIntersectionReplacement R U none) ∧
    (∀ hlt : a + 1 < min Δ.length Δ'.length,
      L.IsUnionIntersectionReplacement R U (some (spehDiscreteResidueIntersection Δ Δ' a hlt)))
  have hL : L.HasIntegralCoordinates Δ.base (-k) b := by
    refine ⟨?_, rfl⟩
    change (complexTwistSegment T (-((a : ℂ) + 1)) Δ).base = _
    rw [complexTwistSegment_base]
    have hcast : (((-k : ℤ) : ℝ) : ℂ) = -((a : ℂ) + 1) := by dsimp [k]; push_cast; rfl
    rw [← hcast, cuspidalComplexTwist_ofReal]
  have hR : R.HasIntegralCoordinates Δ.base i d := by
    refine ⟨?_, ?_⟩
    · simpa [i] using spehDiscreteResidueOuterRight_base F Δ Δ' ρ ρ' hρ hρ' a s hs
    · change d = i + (Δ'.length : ℤ) - 1
      dsimp [d, i]
      omega
  have hU : U.HasIntegralCoordinates Δ.base (-k) d := by
    refine ⟨?_, ?_⟩
    · change Δ.base.twist (-((a : ℝ) + 1)) = _
      simp [k]
    · change d = -k + ((max Δ.length Δ'.length + (a + 1) : ℕ) : ℤ) - 1
      dsimp [d, k]
      omega
  have hpre : Segment.IntervalPrecedes (-k) b i d := by
    change -k < i ∧ i ≤ b + 1 ∧ b < d
    dsimp [k, i, b, d]
    omega
  obtain ⟨hki, hib, hbd⟩ := hpre
  have hfree := Classification.cuspidalIntegralTwistFreeness.{uF, max uF uV} F T
  have hUnion : U.support = L.support ∪ R.support := by
    have hkd : -k ≤ d := hU.lower_le_upper
    have hUeq := segment_eq_of_same_coordinates F hU
      (Segment.ofIntegralInterval_hasIntegralCoordinates Δ.base (-k) d hkd)
    rw [hUeq]
    exact hL.support_union_eq hR hki.le hib hbd.le
  refine ⟨hL.precedes_of_intervalPrecedes hfree hR ⟨hki, hib, hbd⟩, ?_, ?_⟩
  · intro heq
    refine ⟨hUnion, hL.support_inter_eq_empty hfree hR ?_⟩
    dsimp [b, k, i]
    omega
  · intro hlt
    let I := spehDiscreteResidueIntersection Δ Δ' a hlt
    have hI : I.HasIntegralCoordinates Δ.base i b := by
      refine ⟨by simp [I, spehDiscreteResidueIntersection, i], ?_⟩
      change b = i + ((min Δ.length Δ'.length - (a + 1) : ℕ) : ℤ) - 1
      dsimp [b, k, i]
      omega
    have hib' : i ≤ b := hI.lower_le_upper
    have hIeq := segment_eq_of_same_coordinates F hI
      (Segment.ofIntegralInterval_hasIntegralCoordinates Δ.base i b hib')
    refine ⟨hUnion, ?_⟩
    change I.support = L.support ∩ R.support
    rw [hIeq]
    exact hL.support_inter_eq hfree hR hki.le hbd.le hib'

end Langlands.NormalizedIntertwining
