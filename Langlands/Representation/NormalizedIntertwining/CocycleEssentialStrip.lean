import Langlands.Representation.NormalizedIntertwining.SquareIntegrableStrip
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchurOrthogonality
import Langlands.Group.GL.CentralQuotientTopologyProof
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.Category.Contragredient
import Langlands.BaseChange.PadicSquareIntegrableNotInduced

/-! # Irreducibility of induction from essentially square-integrable blocks in a strip

Irreducible blocks that become square-integrable modulo the center after removing the
real exponents `e i` give an irreducible induced representation at every parameter `s` with
`|Re (s i - s j) + (e i - e j)| < 1` for all `i, j`. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory CategoryTheory Classification

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- An irreducible representation that is square-integrable modulo the center is
unitarizable. -/
theorem isUnitarizable_of_isSquareIntegrable_of_isIrreducible {n : ℕ}
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V)
    (hρ : T.IsSquareIntegrable ρ) (hi : ρ.IsIrreducible) :
    letI := T.topology
    IsUnitarizable ρ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  let := T.centralQuotientMeasurableSpace n
  have := T.centralQuotientBorelSpace n
  obtain ⟨μ, hμ⟩ := T.exists_isHaarMeasure_centralQuotient n
  let := hμ
  have htop := (glBlockCentralQuotientTopology p F T n).1
  let := htop.2.1
  let := htop.2.2.1
  let := htop.2.2.2.1
  let := T.centralQuotientHaar_rightInvariant n μ
  let := Langlands.isInvInvariant_of_isMulRightInvariant μ
  obtain ⟨-, c, -⟩ := hρ μ
  exact HarishChandraSchwartz.isUnitarizable_of_isSquareIntegrable
    (Subgroup.center (GeneralLinear n F.Carrier)) le_rfl μ c.acts
    (GeneralLinear.compactOpen_cofinal F T n)
    ((isSquareIntegrableModCentralSubgroup_center_iff ρ μ).mpr (hρ μ)) hi

/-- Removing the real exponent `e + Re s` from the complex twist by `s` of a representation is
the unitary twist by `s - Re s` of the removal of `e`. -/
theorem realPowerTwist_complexTwist {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (e : ℝ) (s : ℂ) :
    realPowerTwist (T.determinantNorm n) (-(e + s.re))
        (twist (T.determinantComplexPower n s) ρ) =
      twist (T.determinantComplexPower n (s - (s.re : ℂ)))
        (realPowerTwist (T.determinantNorm n) (-e) ρ) := by
  rw [realPowerTwist, realPowerTwist, twist_twist, twist_twist,
    ← T.determinantComplexPower_ofReal, ← T.determinantComplexPower_ofReal,
    ← T.determinantComplexPower_add, ← T.determinantComplexPower_add]
  congr 2
  push_cast
  ring

/-- The complex power `|det|^(s - Re s)` takes values of modulus one. -/
theorem norm_determinantComplexPower_sub_re (n : ℕ) (s : ℂ) (g : GeneralLinear n F.Carrier) :
    ‖(T.determinantComplexPower n (s - (s.re : ℂ)) g : ℂ)‖ = 1 := by
  have hg : (0 : ℝ) < ((T.determinantNorm n g : NNReal) : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (T.determinantNorm n g).ne_zero)
  rw [T.determinantComplexPower_apply, Complex.norm_cpow_eq_rpow_re_of_pos hg]
  simp

/-- The exponent data `e + Re s` of the complex twist by `s` of a representation that is
unitarizable after removing the real exponent `e`. -/
def essentialExponentData {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (e : ℝ) (s : ℂ)
    (hu : letI := T.topology; IsUnitarizable (realPowerTwist (T.determinantNorm n) (-e) ρ)) :
    UnitaryExponentData (T.determinantNorm n) (twist (T.determinantComplexPower n s) ρ) where
  exponent := e + s.re
  form := (realPowerTwist_complexTwist T ρ e s).symm ▸
    hu.some.twist _ (norm_determinantComplexPower_sub_re T n s)

/-- The exponent of `essentialExponentData` is `e + Re s`. -/
theorem essentialExponentData_exponent {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (e : ℝ) (s : ℂ)
    (hu : letI := T.topology; IsUnitarizable (realPowerTwist (T.determinantNorm n) (-e) ρ)) :
    (essentialExponentData T ρ e s hu).exponent = e + s.re := rfl

/-- Transport of exponent data along an equality of ranks. -/
def unitaryExponentRankCast {n m : ℕ} (h : n = m)
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (d : letI := T.topology; UnitaryExponentData (T.determinantNorm n) π.representation) :
    letI := T.topology
    UnitaryExponentData (T.determinantNorm m) (h ▸ π).representation := by
  subst m
  exact d

/-- Transport along an equality of ranks keeps the exponent. -/
theorem unitaryExponentRankCast_exponent {n m : ℕ} (h : n = m)
    (π : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (d : letI := T.topology; UnitaryExponentData (T.determinantNorm n) π.representation) :
    (unitaryExponentRankCast T h π d).exponent = d.exponent := by
  subst m
  rfl

/-- The segment product datum of a family of blocks with prescribed segments of matching
degrees. -/
def blockSegmentDatum {n : ℕ} (B : BlockShape n) (π : Blocks.{uF, max uF uV} T B)
    (Δ : Fin B.length → T.Segment.{max uF uV, uF}) (h : ∀ i, (Δ i).degree = B.size i) :
    T.SegmentProductDatum.{max uF uV, uF} n where
  length := B.length
  segments := Δ
  degree_sum := (Finset.sum_congr rfl fun i _ => h i).trans B.sum_eq
  blocks i := (h i).symm ▸ π i

/-- The representation induced from the segment product datum of the blocks is the normalized
product induction of the blocks. -/
theorem blockSegmentDatum_induced_iso {n : ℕ} (B : BlockShape n)
    (π : Blocks.{uF, max uF uV} T B)
    (Δ : Fin B.length → T.Segment.{max uF uV, uF}) (h : ∀ i, (Δ i).degree = B.size i) :
    letI := T.topology
    Nonempty ((blockSegmentDatum T B π Δ h).induced ≅
      (T.normalizedProductInductionFunctor B).obj π) := by
  let := T.topology
  rcases B with ⟨r, size, positive, sum_eq⟩
  dsimp at Δ h π ⊢
  have he : (fun i => (Δ i).degree) = size := funext h
  cases he
  exact ⟨Iso.refl _⟩

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1300000 in
/-- Irreducible blocks that are square-integrable modulo the center after removing real
exponents `e i` give an irreducible induced representation of positive rank at every parameter
`s` with `|Re (s i - s j) + (e i - e j)| < 1` for all `i, j`. -/
theorem essentiallySquareIntegrable_induced_irreducible {N : ℕ} (hN : 0 < N)
    (B : BlockShape N) (π : Blocks.{uF, max uF uV} T B)
    (hπ : ∀ i, letI := T.topology; Representation.IsIrreducible (π i).representation)
    (e : Fin B.length → ℝ)
    (he : ∀ i, letI := T.topology; T.IsSquareIntegrable
      (realPowerTwist (T.determinantNorm (B.size i)) (-(e i)) (π i).representation))
    (s : Fin B.length → ℂ) (hs : ∀ i j, |(s i - s j).re + (e i - e j)| < 1) :
    letI := T.topology
    (induced T B π s).IsIrreducible := by
  let := T.topology
  cases N with
  | zero => omega
  | succ N =>
    let ρ := twistedBlocks T B π s
    have hδ (i : Fin B.length) : Representation.IsIrreducible (ρ i).representation :=
      (Langlands.isIrreducible_twist_iff (T.determinantComplexPower (B.size i) (s i))
        (π i).representation).mpr (hπ i)
    have hunit (i : Fin B.length) : IsUnitarizable
        (realPowerTwist (T.determinantNorm (B.size i)) (-(e i)) (π i).representation) :=
      isUnitarizable_of_isSquareIntegrable_of_isIrreducible T _ (he i)
        ((Langlands.isIrreducible_twist_iff _ _).mpr (hπ i))
    have hisi (i : Fin B.length) : T.IsEssentiallySquareIntegrable (ρ i).representation := by
      refine ⟨e i + (s i).re, ?_⟩
      change T.IsSquareIntegrable (realPowerTwist (T.determinantNorm (B.size i))
        (-(e i + (s i).re))
        (twist (T.determinantComplexPower (B.size i) (s i)) (π i).representation))
      rw [realPowerTwist_complexTwist T]
      let := T.generalLinearTopologicalGroup (B.size i)
      let := T.centralQuotientMeasurableSpace (B.size i)
      let := T.centralQuotientBorelSpace (B.size i)
      intro μ _
      exact isSquareIntegrableModCenter_unitaryTwist _
        (T.isOpen_ker_determinantComplexPower (B.size i) (s i - ((s i).re : ℂ)))
        (norm_determinantComplexPower_sub_re T (B.size i) (s i)) μ (he i μ)
    have hseg (i : Fin B.length) := (segmentEssentialSquareIntegrableClassification.{uF, uV}
      F T (B.size i) (B.positive i) (ρ i) (hδ i)).mp (hisi i)
    choose Δ hΔ hhead using hseg
    let d := blockSegmentDatum T B ρ Δ hΔ
    have hd : d.HasSegmentHeads := hhead
    let u (i : Fin B.length) : UnitaryExponentData (T.determinantNorm (B.size i))
        (ρ i).representation :=
      essentialExponentData T (π i).representation (e i) (s i) (hunit i)
    let v (i : Fin B.length) := unitaryExponentRankCast T (hΔ i).symm (ρ i) (u i)
    have hv (i : Fin B.length) : (v i).exponent = e i + (s i).re :=
      unitaryExponentRankCast_exponent T _ _ _
    have hul : d.multisegment.IsUnlinked := by
      intro A hA A' hA'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA'
      let i' : Fin B.length := i
      let j' : Fin B.length := j
      have hij : |e i' + (s i').re - (e j' + (s j').re)| < 1 := by
        have h := hs i' j'
        rw [Complex.sub_re] at h
        calc |e i' + (s i').re - (e j' + (s j').re)| =
            |(s i').re - (s j').re + (e i' - e j')| := by ring_nf
          _ < 1 := h
      have hp : |(v i').exponent - (v j').exponent| < 1 :=
        (congrArg₂ (fun x y : ℝ => |x - y| < 1) (hv i') (hv j')).mpr hij
      exact segmentHead_not_linked_of_abs_exponent_sub_lt_one.{uF, max uF uV}
        T (Δ i') (Δ j') (d.blocks i) (d.blocks j) (hd i) (hd j) (v i') (v j') hp
    have hi := (segmentHeadProductIrreducibility.{uF, max uF uV} F T N d hd).mpr hul
    obtain ⟨e'⟩ := blockSegmentDatum_induced_iso T B ρ Δ hΔ
    exact (Weil.IsomorphismInvariance.irreducible_iff (SmoothRep.equivOfIso e')).mp hi

end Langlands.NormalizedIntertwining
