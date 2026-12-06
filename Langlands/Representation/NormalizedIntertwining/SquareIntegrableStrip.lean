import Langlands.Representation.Classification.SegmentHeadExponentGap
import Langlands.Representation.Classification.SquareIntegrableInductionIrreducibilityProof
import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.Twist.UnitaryModCenterProof
import Langlands.Representation.Unitary.Twist

/-! Irreducibility of products of discrete-series blocks in a strip of width one. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory Classification GeneralLinear
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

private theorem determinantComplexPower_unitary_part (n : ℕ) (s : ℂ)
    (g : GeneralLinear n F.Carrier) :
    ‖(T.determinantComplexPower n (s - (s.re : ℂ)) g : ℂ)‖ = 1 := by
  have hg : (0 : ℝ) < ((T.determinantNorm n g : ℝ≥0) : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (T.determinantNorm n g).ne_zero)
  rw [T.determinantComplexPower_apply, Complex.norm_cpow_eq_rpow_re_of_pos hg]
  simp

private theorem remove_real_exponent {n : ℕ}
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)) (s : ℂ) :
    letI := T.topology
    realPowerTwist (T.determinantNorm n) (-s.re) (twist (T.determinantComplexPower n s) π.representation) =
      twist (T.determinantComplexPower n (s - (s.re : ℂ))) π.representation := by
  let := T.topology
  have hs : ((-s.re : ℝ) : ℂ) + s = s - (s.re : ℂ) := by
    push_cast
    ring
  rw [realPowerTwist, twist_twist, ← T.determinantComplexPower_ofReal,
    ← T.determinantComplexPower_add, hs]

/-- The real part of a complex determinant twist is its exponent relative
to the unitarizable inducing block. -/
def unitaryExponentData_complexTwist {n : ℕ}
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hπ : letI := T.topology; IsUnitarizable π.representation) (s : ℂ) :
    letI := T.topology
    UnitaryExponentData (T.determinantNorm n) (twist (T.determinantComplexPower n s) π.representation) :=
  { exponent := s.re
    form := (remove_real_exponent T π s).symm ▸
      hπ.some.twist _ (determinantComplexPower_unitary_part T n s) }

private theorem isEssentiallySquareIntegrable_complexTwist {n : ℕ}
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hπ : letI := T.topology; T.IsSquareIntegrable π.representation) (s : ℂ) :
    letI := T.topology
    T.IsEssentiallySquareIntegrable (twist (T.determinantComplexPower n s) π.representation) := by
  let := T.topology
  refine ⟨s.re, ?_⟩
  rw [remove_real_exponent T π s]
  let := T.generalLinearTopologicalGroup n
  let := T.centralQuotientMeasurableSpace n
  let := T.centralQuotientBorelSpace n
  intro μ _
  exact isSquareIntegrableModCenter_unitaryTwist _
    (T.isOpen_ker_determinantComplexPower n (s - (s.re : ℂ)))
    (determinantComplexPower_unitary_part T n s) μ (hπ μ)

private def exponentRankCast {n m : ℕ} (h : n = m)
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (d : letI := T.topology; UnitaryExponentData (T.determinantNorm n) π.representation) :
    letI := T.topology
    UnitaryExponentData (T.determinantNorm m) (h ▸ π).representation := by
  subst m
  exact d

private theorem exponentRankCast_exponent {n m : ℕ} (h : n = m)
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (d : letI := T.topology; UnitaryExponentData (T.determinantNorm n) π.representation) :
    (exponentRankCast T h π d).exponent = d.exponent := by
  subst m
  rfl

private def stripSegmentDatum {n : ℕ} (B : BlockShape n) (π : Blocks.{uF, max uF uV} T B)
    (Δ : Fin B.length → T.Segment.{max uF uV, uF}) (h : ∀ i, (Δ i).degree = B.size i) :
    T.SegmentProductDatum.{max uF uV, uF} n where
  length := B.length
  segments := Δ
  degree_sum := (Finset.sum_congr rfl fun i _ => h i).trans B.sum_eq
  blocks i := (h i).symm ▸ π i

private theorem stripSegmentDatum_induced_iso {n : ℕ} (B : BlockShape n)
    (π : Blocks.{uF, max uF uV} T B)
    (Δ : Fin B.length → T.Segment.{max uF uV, uF}) (h : ∀ i, (Δ i).degree = B.size i) :
    letI := T.topology
    Nonempty ((stripSegmentDatum T B π Δ h).induced ≅ (T.normalizedProductInductionFunctor B).obj π) := by
  let := T.topology
  rcases B with ⟨r, size, positive, sum_eq⟩
  dsimp at Δ h π ⊢
  have he : (fun i => (Δ i).degree) = size := funext h
  cases he
  exact ⟨Iso.refl _⟩

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1300000 in
/-- Irreducible, unitarizable blocks that are square-integrable modulo the
center give an irreducible induced representation of positive rank when their
complex parameters have real parts in an interval of width strictly less than
one. -/
theorem squareIntegrable_induced_irreducible_of_re_sub_lt_one {N : ℕ} (hN : 0 < N)
    (B : BlockShape N) (π : Blocks.{uF, max uF uV} T B)
    (hπ : ∀ i, letI := T.topology
      Representation.IsIrreducible (π i).representation ∧ IsUnitarizable (π i).representation ∧
        T.IsSquareIntegrable (π i).representation)
    (s : Fin B.length → ℂ) (hs : ∀ i j, |(s i - s j).re| < 1) :
    letI := T.topology
    (induced T B π s).IsIrreducible := by
  let := T.topology
  cases N with
  | zero => omega
  | succ N =>
    let ρ := twistedBlocks T B π s
    have hδ (i : Fin B.length) : Representation.IsIrreducible (ρ i).representation :=
      (Langlands.isIrreducible_twist_iff (T.determinantComplexPower (B.size i) (s i))
        (π i).representation).mpr (hπ i).1
    have hisi (i : Fin B.length) : T.IsEssentiallySquareIntegrable (ρ i).representation :=
      isEssentiallySquareIntegrable_complexTwist T (π i) (hπ i).2.2 (s i)
    have hseg (i : Fin B.length) := (segmentEssentialSquareIntegrableClassification.{uF, uV}
      F T (B.size i) (B.positive i) (ρ i) (hδ i)).mp (hisi i)
    choose Δ hΔ hhead using hseg
    let d := stripSegmentDatum T B ρ Δ hΔ
    have hd : d.HasSegmentHeads := hhead
    let u (i : Fin B.length) := unitaryExponentData_complexTwist T (π i) (hπ i).2.1 (s i)
    let v (i : Fin B.length) := exponentRankCast T (hΔ i).symm (ρ i) (u i)
    have hv (i : Fin B.length) : (v i).exponent = (s i).re := exponentRankCast_exponent T _ _ _
    have hul : d.multisegment.IsUnlinked := by
      intro A hA A' hA'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA'
      let i' : Fin B.length := i
      let j' : Fin B.length := j
      have hp : |(v i').exponent - (v j').exponent| < 1 :=
        (congrArg₂ (fun x y : ℝ => |x - y| < 1) (hv i') (hv j')).mpr
          (by simpa only [Complex.sub_re] using hs i' j')
      exact segmentHead_not_linked_of_abs_exponent_sub_lt_one.{uF, max uF uV}
        T (Δ i') (Δ j') (d.blocks i) (d.blocks j) (hd i) (hd j) (v i') (v j') hp
    have hi := (segmentHeadProductIrreducibility.{uF, max uF uV} F T N d hd).mpr hul
    obtain ⟨e⟩ := stripSegmentDatum_induced_iso T B ρ Δ hΔ
    exact (Weil.IsomorphismInvariance.irreducible_iff (SmoothRep.equivOfIso e)).mp hi

end Langlands.NormalizedIntertwining
