import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.Extension
import Langlands.Representation.Whittaker.TwoBlockCellSectionProof
import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.NormalizedIntertwining.AdjointReductionLemmas
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry

/-! # A test section supported on the open cell -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized
open MeasureTheory HarmonicAnalysis Whittaker

universe u v

section Opposite

variable {n : ℕ} (B : BlockShape n) (R : Type*) [Field R]

/-- The opposite radical meets the upper block parabolic trivially. -/
theorem eq_one_of_mem_oppositeUnipotentSubgroup_of_mem_parabolic {g : GeneralLinear n R}
    (hl : g ∈ B.oppositeUnipotentSubgroup R) (hp : g ∈ B.parabolic R) : g = 1 := by
  rw [BlockShape.mem_oppositeUnipotentSubgroup_iff, BlockShape.mem_oppositeParabolic_iff] at hl
  rw [BlockShape.mem_parabolic_iff] at hp
  apply Matrix.GeneralLinearGroup.ext
  intro x y
  obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, s⟩, rfl⟩ := B.indexEquiv.surjective y
  change g (B.index i r) (B.index j s) =
    (1 : Matrix (Fin n) (Fin n) R) (B.index i r) (B.index j s)
  have hne : ∀ {i j : Fin B.length} (r : Fin (B.size i)) (s : Fin (B.size j)), i ≠ j →
      B.index i r ≠ B.index j s := fun r s hij h =>
    hij (Sigma.mk.inj_iff.mp (B.indexEquiv.injective h)).1
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hl.1 i j r s hij, Matrix.one_apply_ne (hne r s hij.ne)]
  · rw [hl.2 i r s]
    simp only [Matrix.one_apply, (B.index i).injective.eq_iff]
  · rw [hp i j r s hij, Matrix.one_apply_ne (hne r s hij.ne')]

end Opposite

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance glT2 (n : ℕ) : T2Space (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearT2Space n

local instance glSigmaCompact (n : ℕ) : SigmaCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearSigmaCompactSpace n

variable {N : ℕ} (B : BlockShape N)

/-- The block Iwahori factorization puts an open subgroup inside `P Q`. -/
theorem exists_openSubgroup_subset_parabolic_mul_opposite :
    ∃ K : OpenSubgroup (GeneralLinear N F.Carrier),
      ∀ k ∈ K, ∃ p ∈ B.parabolic F.Carrier,
        ∃ q ∈ B.oppositeUnipotentSubgroup F.Carrier, k = p * q := by
  obtain ⟨K, -, -, hK⟩ :=
    B.exists_compactOpenSubgroup_hasBlockIwahoriFactorization
      F.canonicalTopologicalData (U := Set.univ) Filter.univ_mem
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨⟨l, m, w⟩, hlmw⟩ :=
    (BlockShape.HasBlockIwahoriFactorization.bijective _ _ hK).2 ⟨k⁻¹, K.inv_mem hk⟩
  have hk' : l.val * m.val * w.val = k⁻¹ := congrArg Subtype.val hlmw
  have hl := (B.mem_iwahoriLower F.Carrier K.toSubgroup l.val).mp l.property
  have hm := (B.mem_iwahoriLevi F.Carrier K.toSubgroup m.val).mp m.property
  have hw := (B.mem_iwahoriUpper F.Carrier K.toSubgroup w.val).mp w.property
  refine ⟨w.val⁻¹ * m.val⁻¹, (B.parabolic F.Carrier).mul_mem
      ((B.parabolic F.Carrier).inv_mem (B.generalSemidirectDecomposition.unipotent_le hw.2))
      ((B.parabolic F.Carrier).inv_mem (B.generalSemidirectDecomposition.levi_le hm.2)),
    l.val⁻¹, (B.oppositeUnipotentSubgroup F.Carrier).inv_mem hl.2, ?_⟩
  rw [← inv_inv k, ← hk']
  group

/-- The `P`-orbit of the base coset under the opposite radical is open. -/
theorem isOpen_cosetOrbit_parabolic_opposite :
    IsOpen (Geometric.cosetOrbit (B.parabolic F.Carrier)
      (B.oppositeUnipotentSubgroup F.Carrier) 1) := by
  obtain ⟨K₀, hK₀⟩ := exists_openSubgroup_subset_parabolic_mul_opposite F B
  exact Whittaker.isOpen_cosetOrbit_one _ _
    (Whittaker.isOpen_mul_of_openSubgroup _ _ K₀ hK₀)

theorem long_mem_maximalCompact : long F B ∈ maximalCompact F.canonicalTopologicalData N := by
  rw [long_eq]
  exact weylRepresentative_mem_maximalCompact F.canonicalTopologicalData B Fin.revPerm

theorem isOpen_maximalCompact' :
    IsOpen (maximalCompact F.canonicalTopologicalData N : Set (GeneralLinear N F.Carrier)) :=
  (maximalCompactOpen F.canonicalTopologicalData (N := N)).isOpen

/-- Conjugation by the long element, from the opposite radical onto the reversed radical. -/
def oppositeToReverse :
    B.oppositeUnipotentSubgroup F.Carrier →* B.reverse.unipotentSubgroup F.Carrier where
  toFun q := ⟨long F B * q.val * (long F B)⁻¹, (mem_reverse F B _).mpr (by
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using q.property)⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' q r := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    group

/-- Conjugation by the inverse long element, from the reversed radical onto the opposite
radical. -/
def reverseToOpposite (n : B.reverse.unipotentSubgroup F.Carrier) :
    B.oppositeUnipotentSubgroup F.Carrier :=
  ⟨(long F B)⁻¹ * n.val * long F B, (mem_reverse F B n.val).mp n.property⟩

theorem oppositeToReverse_reverseToOpposite (n : B.reverse.unipotentSubgroup F.Carrier) :
    oppositeToReverse F B (reverseToOpposite F B n) = n := by
  apply Subtype.ext
  change long F B * ((long F B)⁻¹ * n.val * long F B) * (long F B)⁻¹ = n.val
  group

theorem reverseToOpposite_oppositeToReverse (q : B.oppositeUnipotentSubgroup F.Carrier) :
    reverseToOpposite F B (oppositeToReverse F B q) = q := by
  apply Subtype.ext
  change (long F B)⁻¹ * (long F B * q.val * (long F B)⁻¹) * long F B = q.val
  group

theorem continuous_oppositeToReverse : Continuous (oppositeToReverse F B) :=
  (((continuous_const.mul continuous_subtype_val).mul continuous_const)).subtype_mk _

theorem continuous_reverseToOpposite : Continuous (reverseToOpposite F B) :=
  (((continuous_const.mul continuous_subtype_val).mul continuous_const)).subtype_mk _

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

/-- A compact open subgroup of the reversed radical on which the Whittaker character is
trivial, inside the maximal compact subgroup. -/
def cellSubgroup : Subgroup (B.reverse.unipotentSubgroup F.Carrier) :=
  (maximalCompact F.canonicalTopologicalData N).comap
      (B.reverse.unipotentSubgroup F.Carrier).subtype ⊓
    (entrywiseCharacter ψ.complex N).ker.comap
      (Subgroup.inclusion (B.reverse.unipotentSubgroup_le_upperUnipotent (F := F.Carrier)))

theorem isOpen_cellSubgroup :
    IsOpen (cellSubgroup F B ψ : Set (B.reverse.unipotentSubgroup F.Carrier)) := by
  refine IsOpen.inter ((isOpen_maximalCompact' F).preimage continuous_subtype_val) ?_
  exact (isOpen_ker_entrywiseCharacter F ψ N).preimage (continuous_subtype_val.subtype_mk _)

theorem isCompact_cellSubgroup :
    IsCompact (cellSubgroup F B ψ : Set (B.reverse.unipotentSubgroup F.Carrier)) := by
  have hK : IsCompact ((B.reverse.unipotentSubgroup F.Carrier).subtype ⁻¹'
      (maximalCompact F.canonicalTopologicalData N : Set (GeneralLinear N F.Carrier))) :=
    (B.reverse.isClosed_unipotentSubgroup F.Carrier).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_maximalCompact F.canonicalTopologicalData)
  exact hK.of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_cellSubgroup F B ψ)) Set.inter_subset_left

theorem cellSubgroup_le_maximalCompact {n : B.reverse.unipotentSubgroup F.Carrier}
    (hn : n ∈ cellSubgroup F B ψ) : n.val ∈ maximalCompact F.canonicalTopologicalData N :=
  hn.1

theorem entrywiseCharacter_of_mem_cellSubgroup {n : B.reverse.unipotentSubgroup F.Carrier}
    (hn : n ∈ cellSubgroup F B ψ) :
    entrywiseCharacter ψ.complex N
      (Subgroup.inclusion (B.reverse.unipotentSubgroup_le_upperUnipotent (F := F.Carrier)) n) = 1 :=
  hn.2

/-- The preimage of `cellSubgroup` in the opposite radical. -/
def oppositeCellSubgroup : OpenSubgroup (B.oppositeUnipotentSubgroup F.Carrier) where
  toSubgroup := (cellSubgroup F B ψ).comap (oppositeToReverse F B)
  isOpen' := (isOpen_cellSubgroup F B ψ).preimage (continuous_oppositeToReverse F B)

theorem oppositeCellSubgroup_eq_image :
    (oppositeCellSubgroup F B ψ : Set (B.oppositeUnipotentSubgroup F.Carrier)) =
      reverseToOpposite F B '' (cellSubgroup F B ψ : Set _) := by
  ext q
  constructor
  · intro hq
    exact ⟨oppositeToReverse F B q, hq, reverseToOpposite_oppositeToReverse F B q⟩
  · rintro ⟨n, hn, rfl⟩
    change oppositeToReverse F B (reverseToOpposite F B n) ∈ cellSubgroup F B ψ
    rwa [oppositeToReverse_reverseToOpposite]

theorem isCompact_oppositeCellSubgroup :
    IsCompact (oppositeCellSubgroup F B ψ : Set (B.oppositeUnipotentSubgroup F.Carrier)) := by
  rw [oppositeCellSubgroup_eq_image]
  exact (isCompact_cellSubgroup F B ψ).image (continuous_reverseToOpposite F B)

variable (π : Blocks.{u, v} F.canonicalTopologicalData B)

/-- The inducing representation of the standard block model is smooth. -/
theorem isSmooth_standardInducing (s : Fin B.length → ℂ) :
    IsSmooth (twist (standard F B).half.toMonoidHom
      ((leviAction F B π s).comp (standard F B).split.projection)) :=
  (isSmooth_twist_iff (standard F B).half.toMonoidHom _ (standard F B).half.isOpen_ker).mpr
    (isSmooth_comp _ (continuous_sourceProjection F B)
      (embeddedInducing F.canonicalTopologicalData B π s).isSmooth)

/-- A section of the standard block model at parameter `0` whose values on the open cell are
`v₀` on `w⁻¹ W` and zero elsewhere, `W = cellSubgroup`. -/
theorem exists_cellSection (v₀ : BlockTensor F.canonicalTopologicalData B π) :
    ∃ b : (standard F B).sections (leviAction F B π 0),
      ∀ n : B.reverse.unipotentSubgroup F.Carrier,
        (standard F B).eval (leviAction F B π 0) b ((long F B)⁻¹ * n.val) =
          (cellSubgroup F B ψ : Set (B.reverse.unipotentSubgroup F.Carrier)).indicator
            (fun _ => v₀) n := by
  classical
  let P := B.parabolic F.Carrier
  let Q := B.oppositeUnipotentSubgroup F.Carrier
  have hP : IsClosed (P : Set (GeneralLinear N F.Carrier)) := B.isClosed_parabolic F.Carrier
  have hQ : IsClosed (Q : Set (GeneralLinear N F.Carrier)) :=
    B.isClosed_oppositeUnipotentSubgroup F.Carrier
  let A : Induction.SmoothRep.{0, u, v} ℂ P :=
    Langlands.SmoothRep.of _ (isSmooth_standardInducing F B π 0)
  let S := Geometric.orbitStabilizer P Q 1
  let σ := A.obj.ρ.comp (Geometric.stabilizerToInducing P Q 1)
  have hS : ∀ s : S, s = 1 := by
    intro s
    have hs := (Geometric.stabilizerToInducing P Q 1 s).property
    rw [Geometric.stabilizerToInducing_apply, inv_one, one_mul, mul_one] at hs
    exact Subtype.ext (Subtype.ext
      (eq_one_of_mem_oppositeUnipotentSubgroup_of_mem_parabolic B F.Carrier s.val.property hs))
  let W' := oppositeCellSubgroup F B ψ
  let f0 : Q → BlockTensor F.canonicalTopologicalData B π :=
    (W' : Set Q).indicator (fun _ => v₀)
  have hcov : ∀ (s : S) (q : Q), f0 ((s : Q) * q) = σ s (f0 q) := by
    intro s q
    rw [hS s]
    simp
  have hK : ∀ (k : W') (q : Q), f0 (q * (k : Q)) = f0 q := by
    intro k q
    have hmem : q * (k : Q) ∈ W' ↔ q ∈ W' := W'.toSubgroup.mul_mem_cancel_right k.property
    simp only [f0]
    by_cases hq : q ∈ W'
    · rw [Set.indicator_of_mem (hmem.mpr hq), Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem (mt hmem.mp hq), Set.indicator_of_notMem hq]
  have hc : IsCompact (Induction.quotientSupport S f0) := by
    rcases eq_or_ne v₀ 0 with h0 | h0
    · have : Function.support f0 = ∅ := by
        rw [Function.support_eq_empty_iff]
        funext q
        simp [f0, h0]
      rw [Induction.quotientSupport, this, Set.image_empty]
      exact isCompact_empty
    · have : Function.support f0 = (W' : Set Q) := by
        rw [Set.support_indicator, Function.support_const h0, Set.inter_univ]
      rw [Induction.quotientSupport, this]
      exact (isCompact_oppositeCellSubgroup F B ψ).image continuous_quotient_mk'
  let g := Induction.compactFunctionOf S σ f0 hcov W' hK hc
  have hZ : IsClosed ((fun x : Geometric.cosetOrbit P Q 1 =>
      (x : Induction.LeftQuotient P)) ⁻¹' Geometric.cosetOrbit P Q 1) := by
    rw [Subtype.coe_preimage_self]
    exact isClosed_univ
  obtain ⟨f, -, hfQ⟩ := Geometric.closedOrbitSectionExtension.{u, v}
    (GeneralLinear N F.Carrier) P Q hP hQ 1
    (Geometric.cosetOrbit P Q 1) (isOpen_cosetOrbit_parabolic_opposite F B) subset_rfl hZ A g
  refine ⟨(standard F B).ind (leviAction F B π 0) (long F B) f.val, fun n => ?_⟩
  calc (standard F B).eval (leviAction F B π 0)
        ((standard F B).ind (leviAction F B π 0) (long F B) f.val) ((long F B)⁻¹ * n.val)
      = Induction.eval P A.obj.ρ f.val (1⁻¹ * (reverseToOpposite F B n : _)) := by
        rw [inv_one, one_mul]
        rfl
    _ = f0 (reverseToOpposite F B n) := hfQ _
    _ = _ := by
        simp only [f0]
        by_cases hn : n ∈ cellSubgroup F B ψ
        · have hq : reverseToOpposite F B n ∈ W' := by
            change oppositeToReverse F B (reverseToOpposite F B n) ∈ cellSubgroup F B ψ
            rwa [oppositeToReverse_reverseToOpposite]
          rw [Set.indicator_of_mem hq, Set.indicator_of_mem hn]
        · have hq : reverseToOpposite F B n ∉ W' := by
            change oppositeToReverse F B (reverseToOpposite F B n) ∉ cellSubgroup F B ψ
            rwa [oppositeToReverse_reverseToOpposite]
          rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hn]


/-- The cell section in the compact-picture model at parameter `0`. Its parameter transports
`extendParameterEquiv π 0 t` have the same values on `w⁻¹ N'` at every parameter `t`. -/
theorem exists_inducedCellSection (v₀ : BlockTensor F.canonicalTopologicalData B π) :
    ∃ b : induced F.canonicalTopologicalData B π 0, ∀ (t : Fin B.length → ℂ)
      (n : B.reverse.unipotentSubgroup F.Carrier),
        (standard F B).eval (leviAction F B π t) (source F B π t (extendParameterEquiv π 0 t b))
            ((long F B)⁻¹ * n.val) =
          (cellSubgroup F B ψ : Set (B.reverse.unipotentSubgroup F.Carrier)).indicator
            (fun _ => v₀) n := by
  obtain ⟨b₀, hb₀⟩ := exists_cellSection F B ψ π v₀
  refine ⟨(source F B π 0).symm b₀, fun t n => ?_⟩
  have h0 : ∀ g, inducedEval ((source F B π 0).symm b₀) g =
      (standard F B).eval (leviAction F B π 0) b₀ g := by
    intro g
    rw [← source_eval]
    congr 1
  rw [source_eval]
  change inducedEval (extendParameter ((source F B π 0).symm b₀) t) _ = _
  rw [inducedEval_extendParameter, h0, hb₀ n]
  by_cases hn : n ∈ cellSubgroup F B ψ
  · have hk : (long F B)⁻¹ * n.val ∈ maximalCompact F.canonicalTopologicalData N :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (long_mem_maximalCompact F B))
        (cellSubgroup_le_maximalCompact F B ψ hn)
    rw [iwasawaTwist_of_mem _ hk, Units.val_one, one_smul]
  · rw [Set.indicator_of_notMem hn, smul_zero]

variable [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)]
  [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μ : Measure F.Carrier)
  [μ.IsAddHaarMeasure] (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))

/-- On a section with the cell values of `exists_cellSection`, the Jacquet integrand is the
indicator of `cellSubgroup` with value `ω v₀`. -/
theorem cellIntegrand_eq_indicator {t : Fin B.length → ℂ}
    (f : (standard F B).sections (leviAction F B π t))
    (v₀ : BlockTensor F.canonicalTopologicalData B π)
    (hf : ∀ n : B.reverse.unipotentSubgroup F.Carrier,
      (standard F B).eval (leviAction F B π t) f ((long F B)⁻¹ * n.val) =
        (cellSubgroup F B ψ : Set (B.reverse.unipotentSubgroup F.Carrier)).indicator
          (fun _ => v₀) n) :
    cellIntegrand F B π μ ψ ω t f =
      (cellSubgroup F B ψ : Set (B.reverse.unipotentSubgroup F.Carrier)).indicator
        (fun _ => ω v₀) := by
  funext n
  change ω ((standard F B).eval (leviAction F B π t) f ((long F B)⁻¹ * n.val)) *
    (entrywiseCharacter ψ.complex N (Subgroup.inclusion
      (B.reverse.unipotentSubgroup_le_upperUnipotent (F := F.Carrier)) n) : ℂ)⁻¹ = _
  rw [hf n]
  by_cases hn : n ∈ cellSubgroup F B ψ
  · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn,
      entrywiseCharacter_of_mem_cellSubgroup F B ψ hn, Units.val_one, inv_one, mul_one]
  · rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn, map_zero, zero_mul]

/-- The Jacquet integral of a section with the cell values of `exists_cellSection` converges
absolutely to `μ(W) ω(v₀)`. -/
theorem hasIntegral_of_eval_cell {t : Fin B.length → ℂ}
    (f : (standard F B).sections (leviAction F B π t))
    (v₀ : BlockTensor F.canonicalTopologicalData B π)
    (hf : ∀ n : B.reverse.unipotentSubgroup F.Carrier,
      (standard F B).eval (leviAction F B π t) f ((long F B)⁻¹ * n.val) =
        (cellSubgroup F B ψ : Set (B.reverse.unipotentSubgroup F.Carrier)).indicator
          (fun _ => v₀) n) :
    (jacquetCell F B μ).HasIntegral (entrywiseCharacter ψ.complex N) (standard F B)
      (leviAction F B π t) ω f
      (((jacquetCell F B μ).μ.real
        (cellSubgroup F B ψ : Set (B.reverse.unipotentSubgroup F.Carrier)) : ℂ) * ω v₀) := by
  let ν : Measure (B.reverse.unipotentSubgroup F.Carrier) := (jacquetCell F B μ).μ
  have : ν.IsHaarMeasure := (jacquetCell F B μ).haar
  have hW : MeasurableSet (cellSubgroup F B ψ : Set (B.reverse.unipotentSubgroup F.Carrier)) :=
    (isOpen_cellSubgroup F B ψ).measurableSet
  have he := cellIntegrand_eq_indicator F B ψ π μ ω f v₀ hf
  refine ⟨?_, ?_⟩
  · change Integrable (cellIntegrand F B π μ ψ ω t f) ν
    rw [he]
    exact (integrableOn_const ((isCompact_cellSubgroup F B ψ).measure_lt_top (μ := ν)).ne
      ).integrable_indicator hW
  · change ∫ n, cellIntegrand F B π μ ψ ω t f n ∂ν = _
    rw [he, integral_indicator_const _ hW, Complex.real_smul]
    rfl

/-- The cell measure of `cellSubgroup` is positive and finite. -/
theorem cellSubgroup_measureReal_pos :
    0 < (jacquetCell F B μ).μ.real
      (cellSubgroup F B ψ : Set (B.reverse.unipotentSubgroup F.Carrier)) := by
  let ν : Measure (B.reverse.unipotentSubgroup F.Carrier) := (jacquetCell F B μ).μ
  have : ν.IsHaarMeasure := (jacquetCell F B μ).haar
  exact ENNReal.toReal_pos
    ((isOpen_cellSubgroup F B ψ).measure_pos ν ⟨1, (cellSubgroup F B ψ).one_mem⟩).ne'
    ((isCompact_cellSubgroup F B ψ).measure_lt_top (μ := ν)).ne

variable {ω}

/-- For a nonzero `ω` there is a section in the compact-picture model at parameter `0` whose
transport to every parameter has Jacquet integral one, absolutely convergent. -/
theorem exists_normalizedCellSection (hω : ω ≠ 0) :
    ∃ b : induced F.canonicalTopologicalData B π 0, ∀ t : Fin B.length → ℂ,
      (jacquetCell F B μ).HasIntegral (entrywiseCharacter ψ.complex N) (standard F B)
        (leviAction F B π t) ω (source F B π t (extendParameterEquiv π 0 t b)) 1 := by
  obtain ⟨v, hv⟩ : ∃ v, ω v ≠ 0 := by
    by_contra h
    push Not at h
    exact hω (LinearMap.ext h)
  let c : ℝ := (jacquetCell F B μ).μ.real
    (cellSubgroup F B ψ : Set (B.reverse.unipotentSubgroup F.Carrier))
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cellSubgroup_measureReal_pos F B ψ μ).ne'
  let v₀ : BlockTensor F.canonicalTopologicalData B π := ((c : ℂ) * ω v)⁻¹ • v
  obtain ⟨b, hb⟩ := exists_inducedCellSection F B ψ π v₀
  refine ⟨b, fun t => ?_⟩
  have h := hasIntegral_of_eval_cell F B ψ π μ ω _ v₀ (hb t)
  have h1 : (c : ℂ) * ω v₀ = 1 := by
    simp only [v₀, map_smul, smul_eq_mul]
    field_simp
  exact ⟨h.1, h.2.trans h1⟩

end Langlands.Endoscopy.GenericIntertwining.BlockModels
