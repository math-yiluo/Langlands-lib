import Langlands.Representation.Classification.CuspidalScalarNorm
import Langlands.Representation.Classification.SegmentHeadSupportSplit
import Langlands.Representation.Classification.SegmentQuotientJacquetFactorsProof

/-! # The first block scalar in an upper Jacquet module of a segment quotient -/

noncomputable section

namespace Langlands

open GeneralLinear PadicField.TopologicalData CategoryTheory
open scoped BigOperators NNReal

universe uF uV

namespace FiniteTensor

/-- Tensoring operators that are scalar at a given group element multiplies their scalars. -/
theorem external_eq_scalar_apply {K I : Type*} [CommRing K] [Fintype I]
    {H V : I → Type*} [∀ i, Group (H i)] [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (ρ : ∀ i, Representation K (H i) (V i)) (g : ∀ i, H i) (c : I → K)
    (h : ∀ i v, ρ i (g i) v = c i • v) (v : PiTensorProduct K V) :
    external ρ g v = (∏ i, c i) • v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod a f =>
    rw [map_smul, external_tprod, show (fun i => ρ i (g i) (f i)) =
      (fun i => c i • f i) from funext (fun i => h i (f i))]
    exact (congrArg (fun x => a • x) (MultilinearMap.map_smul_univ (PiTensorProduct.tprod K) c f)).trans
      (smul_comm a (∏ i, c i) _)
  | add v w hv hw => rw [map_add, hv, hw, smul_add]

end FiniteTensor

namespace GeneralLinear.BlockShape

/-- The scalar matrix in the first block, with identity in every later block. -/
def firstBlockLeviScalar {n : ℕ} (B : BlockShape n) (R : Type*) [CommRing R]
    (a : Rˣ) : B.Levi R :=
  B.blockScalarLevi R (fun i => if i.val = 0 then a else 1)

end GeneralLinear.BlockShape

namespace Classification

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- Scalar value for `j` copies of the cuspidal character, with mean determinant shift `s`. -/
def segmentScalarValue (ρ : CuspidalDatum.{uV, uF} T) (j : ℕ) (s : ℝ)
    (a : F.Carrierˣ) : ℂ :=
  (ρ.scalarCharacter a : ℂ) ^ j *
    (((T.normalizedAbsUnits a : ℝ≥0) : ℝ) ^ ((j : ℝ) * (ρ.rank : ℝ) * s) : ℝ)

private theorem scalarCharacter_twist_value (ρ : CuspidalDatum.{uV, uF} T) (s : ℝ)
    (a : F.Carrierˣ) :
    ((ρ.twist s).scalarCharacter a : ℂ) =
      (ρ.scalarCharacter a : ℂ) *
        (((T.normalizedAbsUnits a : ℝ≥0) : ℝ) ^ ((ρ.rank : ℝ) * s) : ℝ) := by
  let := T.topology
  have h := (ρ.twist s).scalarCharacter_eq_of_isRepresentedBy
    (SegmentHeadSupport.twistRep T s ρ.representative)
    (SegmentHeadSupport.isRepresentedBy_twistRep T s ρ.isRepresentedBy_representative)
    _ (hasScalarCharacter_twist _ ρ.scalarCharacter_acts)
  rw [h]
  simp only [MonoidHom.mul_apply, Units.val_mul, CuspidalDatum.twist_rank]
  change (ρ.scalarCharacter a : ℂ) *
    (T.determinantPowerCharacter ρ.rank s (GeneralLinear.scalar a) : ℂ) = _
  rw [T.coe_determinantPowerCharacter_scalar]

/-- Shifting the cuspidal base adds to the mean shift. -/
theorem segmentScalarValue_twist (ρ : CuspidalDatum.{uV, uF} T) (j : ℕ) (s t : ℝ)
    (a : F.Carrierˣ) :
    segmentScalarValue (ρ.twist s) j t a = segmentScalarValue ρ j (s + t) a := by
  have ha : (0 : ℝ) < ((T.normalizedAbsUnits a : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (T.normalizedAbsUnits a).ne_zero)
  simp only [segmentScalarValue, CuspidalDatum.twist_rank, scalarCharacter_twist_value, mul_pow]
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le,
    mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add ha]
  congr 3
  ring

/-- Scalar of the terminal `j` entries of the segment, including the empty and whole cases. -/
def segmentTerminalScalar (Δ : Segment.{uV, uF} T) (j : ℕ) (a : F.Carrierˣ) : ℂ :=
  segmentScalarValue Δ.base j ((Δ.length : ℝ) - ((j : ℝ) + 1) / 2) a

/-- The central scalar of a segment quotient comes from all members of the segment. -/
theorem segmentQuotient_scalar_apply (Δ : Segment.{max uF uV, uF} T)
    (π : letI := T.topology;
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentQuotient Δ π) (a : F.Carrierˣ) :
    letI := T.topology
    ∀ v : π, π.representation (GeneralLinear.scalar a) v =
      segmentTerminalScalar Δ Δ.length a • v := by
  let := T.topology
  intro v
  have h := (segmentConstituentCentralCharacter.{uF, max uF uV} F T Δ
    Δ.base.scalarCharacter Δ.base.representative Δ.base.isRepresentedBy_representative
    Δ.base.scalarCharacter_acts).2.2 π (Or.inr hπ) a v
  have he : (Δ.length : ℝ) - ((Δ.length : ℝ) + 1) / 2 = ((Δ.length : ℝ) - 1) / 2 := by ring
  simpa only [MonoidHom.mul_apply, Units.val_mul, MonoidHom.pow_apply, MonoidHom.comp_apply,
    Units.val_pow_eq_pow_val, T.coe_determinantPowerCharacter_scalar, Segment.degree, Segment.rank,
    Nat.cast_mul, segmentTerminalScalar, segmentScalarValue, he] using h

private theorem scalar_apply_of_rank_cast {r s : ℕ} (h : r = s)
    (A : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear s F.Carrier))
    (a : F.Carrierˣ) (z : ℂ)
    (hA : letI := T.topology;
      ∀ v : (h.symm ▸ A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier)),
        (h.symm ▸ A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier)).representation
          (GeneralLinear.scalar a) v = z • v) :
    letI := T.topology
    ∀ v : A, A.representation (GeneralLinear.scalar a) v = z • v := by
  subst s
  exact hA

/-- The first block of a nonzero upper Jacquet module of a segment quotient
corresponds to a terminal interval of the segment. -/
def SegmentJacquetFirstBlockScalarStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData),
    letI := T.topology
    ∀ (Δ : Segment.{max uF uV, uF} T)
      (π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier)),
      T.IsSegmentQuotient Δ π →
        ∀ (B : BlockShape Δ.degree) (hB : 0 < B.length),
          Subsingleton (B.JacquetModule π.representation) ∨
            ∃ j : ℕ, 0 < j ∧ j ≤ Δ.length ∧ B.size ⟨0, hB⟩ = j * Δ.rank ∧
              ∀ (a : F.Carrierˣ) (v : B.JacquetModule π.representation),
                T.normalizedJacquet B π.representation (B.firstBlockLeviScalar F.Carrier a) v =
                  segmentTerminalScalar Δ j a • v

theorem segmentJacquetFirstBlockScalar : SegmentJacquetFirstBlockScalarStatement.{uF, uV} := by
  intro p hp F T
  let := T.topology
  intro Δ π hπ B hB
  rcases segmentQuotientJacquetFactors.{uF, uV} F T Δ π hπ B with hzero |
    ⟨k, Γ, hdeg, σ, hk, hsize, hsum, hlen, hbase, hΓ, ⟨e⟩⟩
  · exact Or.inl hzero
  let i₀ : Fin B.length := ⟨0, hB⟩
  let j := k i₀
  have hj : j ≤ Δ.length := by
    rw [← hsum]
    exact Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
  have hterm : (Γ i₀).base = Δ.member (Δ.length - j) := by
    have hnone (i : Fin B.length) : ¬ i < i₀ := fun h => (Nat.not_lt_zero i.val) h
    simpa only [hnone, Finset.filter_false, Finset.sum_empty, Nat.sub_zero] using hbase i₀
  refine Or.inr ⟨j, hk i₀, hj, (hsize i₀).trans (Nat.mul_comm _ _), fun a v => ?_⟩
  have hscalar : ∀ x : σ i₀, (σ i₀).representation (GeneralLinear.scalar a) x =
      segmentTerminalScalar Δ j a • x := by
    apply scalar_apply_of_rank_cast (T := T) (hdeg i₀)
    have h := segmentQuotient_scalar_apply (Γ i₀) _ (hΓ i₀) a
    have hc : segmentTerminalScalar (Γ i₀) (Γ i₀).length a = segmentTerminalScalar Δ j a := by
      unfold segmentTerminalScalar
      rw [hlen i₀, hterm, Segment.member, segmentScalarValue_twist, Nat.cast_sub hj]
      congr 1
      ring
    exact fun x => (h x).trans (congrArg (fun z : ℂ => z • x) hc)
  let g := B.firstBlockLeviScalar F.Carrier a
  let c (i : Fin B.length) := if i = i₀ then segmentTerminalScalar Δ j a else 1
  have hc (i : Fin B.length) (x : σ i) : (σ i).representation (g i) x = c i • x := by
    by_cases hi : i = i₀
    · subst i
      simpa [g, c, BlockShape.firstBlockLeviScalar, i₀] using hscalar x
    · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [g, c, BlockShape.firstBlockLeviScalar, hi, hne]
  apply e.injective
  calc
    e (T.normalizedJacquet B π.representation g v) =
        B.blockTensor (fun i => (σ i).representation) g (e v) :=
      LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v
    _ = (∏ i, c i) • e v := FiniteTensor.external_eq_scalar_apply _ g c hc _
    _ = e (segmentTerminalScalar Δ j a • v) := by
      rw [map_smul, show (∏ i, c i) = segmentTerminalScalar Δ j a from
        Fintype.prod_ite_eq' i₀ (fun _ => segmentTerminalScalar Δ j a)]

end Classification

end Langlands
