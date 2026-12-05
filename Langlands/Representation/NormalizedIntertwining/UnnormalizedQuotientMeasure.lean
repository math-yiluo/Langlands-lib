import Langlands.Representation.NormalizedIntertwining.UnnormalizedGroupData
import Langlands.Group.GL.InversionUnipotentHaar
import Langlands.Group.GL.UpperUnipotentFactorizationProof
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.TriangularTranslationProof
import Langlands.Analysis.Local.QuotientFactorization
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientMass
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.CompactOpenCoverUnimodularityProof
import Langlands.Representation.Geometric.StandardIntersectionsProof
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof
import Langlands.Representation.CuspidalSupport.BlockPermutation
import Langlands.BaseChange.TraceDistributionHaarScaling

/-!
# The inversion measure is a compatible quotient measure

Let `B` be a block shape of `N` and `σ` a permutation of its blocks. Write `U` for the block
radical of `P_B` and set `U' = w_σ⁻¹ U_{σB} w_σ`. The inversion subgroup is
`N_σ = U₀ ∩ τ U₀⁻ τ⁻¹`, where `U₀` and `U₀⁻` are the full upper and lower unipotent
subgroups and `τ = B.blockPermutation σ⁻¹` acts by its permutation matrix.

The Library's `inversionMeasure` on `(U ∩ U') \ U'` is the pushforward of the product of
copies of an additive Haar measure of `F` over the coordinates of `N_σ`. This module proves
that it is compatible, in the sense of `QuotientIntegration.IsCompatible`, with suitable
Haar measures on `U'` and `U ∩ U'`. This supplies the hypothesis `hqν` of the Library's
standard intertwining operators. See the paired Markdown.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal

namespace Langlands.GeneralLinear

universe u

/-! ### Right translation in inversion coordinates -/

section RightTranslation

variable {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {r : ℕ}

/-- After subtracting the identity, a right translation in inversion coordinates depends at a
root only on the coordinates of strictly smaller gap. -/
theorem inversionCoordinates_mul_right_sub_depends {w : Equiv.Perm (Fin r)}
    (a : inversionUnipotent K w) (ij : InversionRoot w) (X Y : InversionRoot w → K)
    (heq : ∀ kl : InversionRoot w, inversionRootGap kl < inversionRootGap ij → X kl = Y kl) :
    inversionCoordinates w ((inversionCoordinates w).symm X * a) ij - X ij =
      inversionCoordinates w ((inversionCoordinates w).symm Y * a) ij - Y ij := by
  let e := inversionCoordinates (F := K) w
  let hU := inversionUnipotent_le_upperUnipotent (F := K) w
  let ι : inversionUnipotent K w → upperUnipotent r K := fun b => ⟨b.val, hU b.2⟩
  let j : UpperEntryPair r := ⟨ij.val, ij.2.1⟩
  have hentry (b : inversionUnipotent K w) : e b ij = upperEntryCoordinates r (ι b) j :=
    (upperEntryCoordinates_apply (ι b) j).symm
  have hmul (b c : inversionUnipotent K w) : ι (b * c) = ι b * ι c := rfl
  have hX : X ij = upperEntryCoordinates r (ι (e.symm X)) j := by
    rw [← hentry, Homeomorph.apply_symm_apply]
  have hY : Y ij = upperEntryCoordinates r (ι (e.symm Y)) j := by
    rw [← hentry, Homeomorph.apply_symm_apply]
  change e (e.symm X * a) ij - X ij = e (e.symm Y * a) ij - Y ij
  rw [hentry, hentry, hmul, hmul, upperEntryCoordinates_mul, upperEntryCoordinates_mul, hX, hY]
  have hsum :
      (∑ k : {k : Fin r // j.val.1 < k ∧ k < j.val.2},
        upperEntryCoordinates r (ι (e.symm X)) ⟨(j.val.1, k), k.2.1⟩ *
          upperEntryCoordinates r (ι a) ⟨(k, j.val.2), k.2.2⟩) =
      ∑ k : {k : Fin r // j.val.1 < k ∧ k < j.val.2},
        upperEntryCoordinates r (ι (e.symm Y)) ⟨(j.val.1, k), k.2.1⟩ *
          upperEntryCoordinates r (ι a) ⟨(k, j.val.2), k.2.2⟩ := by
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    rw [upperEntryCoordinates_inversionCoordinates_symm,
      upperEntryCoordinates_inversionCoordinates_symm, inversionRootExtension,
      inversionRootExtension]
    split_ifs with hk
    · apply heq
      have ha : ij.val.1.val < k.val.val := k.2.1
      have hb : k.val.val < ij.val.2.val := k.2.2
      show k.val.val - ij.val.1.val < ij.val.2.val - ij.val.1.val
      omega
    · rfl
  rw [hsum]
  abel

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

/-- Right translation in inversion coordinates preserves the product of copies of an additive
translation-invariant sigma-finite measure. -/
theorem inversionCoordinates_mul_right_measurePreserving (μF : Measure K) [SigmaFinite μF]
    [μF.IsAddLeftInvariant] {w : Equiv.Perm (Fin r)} (a : inversionUnipotent K w) :
    MeasurePreserving (fun X => inversionCoordinates w ((inversionCoordinates w).symm X * a))
      (Measure.pi fun _ => μF) (Measure.pi fun _ => μF) := by
  let e := inversionCoordinates (F := K) w
  let f : (InversionRoot w → K) → InversionRoot w → K := fun X => e (e.symm X * a) - X
  have hf : Continuous f :=
    (e.continuous.comp (e.symm.continuous.mul continuous_const)).sub continuous_id
  have hp := HarmonicAnalysis.finiteTriangularTranslation (InversionRoot w) (fun _ => K)
    (fun _ => μF) inversionRootGap f hf.measurable
    (fun ij X Y h => inversionCoordinates_mul_right_sub_depends a ij X Y h)
  have he : (fun X ij => f X ij + X ij) = fun X => e (e.symm X * a) := by
    funext X ij
    exact sub_add_cancel _ _
  rw [he] at hp
  exact hp

/-- Transporting the product of copies of an additive translation-invariant sigma-finite
measure through the inverse coordinate map gives a right-invariant measure on the inversion
subgroup `U₀ ∩ w U₀⁻ w⁻¹`. -/
theorem isMulRightInvariant_map_inversionCoordinates_symm (μF : Measure K) [SigmaFinite μF]
    [μF.IsAddLeftInvariant] (w : Equiv.Perm (Fin r))
    [MeasurableSpace (inversionUnipotent K w)] [BorelSpace (inversionUnipotent K w)] :
    IsMulRightInvariant (Measure.map (inversionCoordinates w).symm
      (Measure.pi fun _ : InversionRoot w => μF)) := by
  constructor
  intro a
  have hp := inversionCoordinates_mul_right_measurePreserving μF a
  rw [Measure.map_map (continuous_mul_const a).measurable
    (inversionCoordinates w).symm.continuous.measurable]
  have h : (fun x => x * a) ∘ (inversionCoordinates w).symm =
      (inversionCoordinates w).symm ∘
        (fun X => inversionCoordinates w ((inversionCoordinates w).symm X * a)) := by
    funext X
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  rw [h, ← Measure.map_map (inversionCoordinates w).symm.continuous.measurable hp.measurable,
    hp.map_eq]

end RightTranslation

end Langlands.GeneralLinear

namespace Langlands.QuotientIntegration

/-! ### Right Haar measures and compatible quotient measures -/

universe uG uX

/-- In a locally compact group in which every compact set lies in a compact subgroup, every
element lies in a compact open subgroup. -/
theorem exists_compact_openSubgroup_mem {X : Type uX} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [LocallyCompactSpace X]
    (h : ∀ C : Set X, IsCompact C → ∃ K : Subgroup X, IsCompact (K : Set X) ∧ C ⊆ K)
    (g : X) : ∃ K : OpenSubgroup X, IsCompact (K : Set X) ∧ g ∈ K := by
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds (1 : X)
  obtain ⟨K, hKc, hCK⟩ := h (insert g V) (hVc.insert g)
  have hKV : (K : Set X) ∈ 𝓝 (1 : X) :=
    Filter.mem_of_superset hV fun v hv => hCK (Set.mem_insert_of_mem g hv)
  exact ⟨⟨K, K.isOpen_of_mem_nhds hKV⟩, hKc, hCK (Set.mem_insert g V)⟩

/-- A group whose elements lie in compact open subgroups, with a closed subgroup, carries
regular two-sided Haar measures on both and a compatible quotient measure. -/
theorem exists_isCompatible_of_compactOpenCover {G : Type uG} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hG : ∀ g : G, ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ g ∈ K)
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G))
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)] :
    ∃ (μG : Measure G) (μH : Measure H) (ν : Measure (LeftQuotient H))
      (_ : IsHaarMeasure μG) (_ : μG.Regular) (_ : IsMulRightInvariant μG)
      (_ : IsHaarMeasure μH) (_ : μH.Regular) (_ : IsMulRightInvariant μH),
      IsCompatible H μG μH ν := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  let μG : Measure G := haar
  let μH : Measure H := haar
  have hR := Haar.compactOpenCoverUnimodularity hG
  have : IsMulRightInvariant μG := hR.1 μG
  have : IsMulRightInvariant μH := hR.2 H hH μH
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hH μG μH
  exact ⟨μG, μH, ν, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hν⟩

/-- **Compatible measures in a quotient chart.** Let `m : H × X ≃ₜ G` be an ordered
factorization `m (h, x) = h * s x` through a continuous homomorphism `s : X →* G` from a
locally compact second countable group `X`. Every quotient measure compatible with some pair
`(μG, μH)` is a nonzero multiple of the image, under the chart `X ≃ₜ H \ G`, of any right Haar
measure `μX` on `X`. -/
theorem IsCompatible.exists_eq_smul_map_factorQuotientHomeomorph {G : Type uG} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
    {X : Type uX} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (s : X →* G) (m : H × X ≃ₜ G) (hm : ∀ p : H × X, m p = p.1.val * s p.2)
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    {μG : Measure G} {μH : Measure H} [IsMulRightInvariant μH] {ν : Measure (LeftQuotient H)}
    (hν : IsCompatible H μG μH ν) (μX : Measure X) [IsMulRightInvariant μX]
    [IsFiniteMeasureOnCompacts μX] [μX.IsOpenPosMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ν = c • Measure.map (factorQuotientHomeomorph H s m hm) μX := by
  let κ := factorQuotientHomeomorph H s m hm
  have : ν.Regular := hν.regular
  let ν₁ : Measure X := Measure.map κ.symm ν
  have hκmul (y : X) : (fun x => x * y) ∘ κ.symm = κ.symm ∘ rightTranslate H (s y) := by
    funext q
    apply κ.injective
    have e : κ (κ.symm q * y) = rightTranslate H (s y) (κ (κ.symm q)) := by
      simp only [κ, factorQuotientHomeomorph_apply, map_mul, rightTranslate_mk]
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    rw [e, Homeomorph.apply_symm_apply]
  have : IsMulRightInvariant ν₁ := ⟨fun y => by
    change Measure.map (· * y) (Measure.map κ.symm ν) = Measure.map κ.symm ν
    rw [Measure.map_map (continuous_mul_const y).measurable κ.symm.continuous.measurable,
      hκmul y, ← Measure.map_map κ.symm.continuous.measurable
        (rightTranslate H (s y)).continuous.measurable, (hν.right_invariant (s y)).map_eq]⟩
  have : IsFiniteMeasureOnCompacts ν₁ := IsFiniteMeasureOnCompacts.map ν κ.symm
  have hν₁ : Measure.map κ ν₁ = ν := by
    rw [Measure.map_map κ.continuous.measurable κ.symm.continuous.measurable,
      Homeomorph.self_comp_symm, Measure.map_id]
  have : ν.IsOpenPosMeasure := hν.isOpenPosMeasure
  have : ν₁.IsOpenPosMeasure := κ.symm.continuous.isOpenPosMeasure_map κ.symm.surjective
  obtain ⟨c0, -, h⟩ := exists_eq_smul_of_isMulRightInvariant μX ν₁
  refine ⟨c0, fun hc => hν.nonzero ?_, ?_⟩
  · rw [← hν₁, h, hc, zero_smul, Measure.map_zero]
  · rw [← hν₁, h, Measure.map_smul]
    exact κ.continuous.aemeasurable

end Langlands.QuotientIntegration

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Geometric Aubert.General

universe uF

/-! ### Inversion roots of the block permutation -/

section InversionRoots

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- `τ⁻¹` carries position `a` of block `i` of `σB` to position `a` of block `σ⁻¹ i` of `B`. -/
theorem blockPermutation_inv_index (i : Fin B.length)
    (a : Fin ((permutedShape B σ).size i)) :
    (B.blockPermutation σ⁻¹)⁻¹ ((permutedShape B σ).index i a) = B.index (σ⁻¹ i) a :=
  B.blockPermutation_symm_index σ⁻¹ i a

/-- Comparison of coordinates in blocks: an earlier block lies before a later one. -/
theorem le_of_index_lt (C : BlockShape N) {i j : Fin C.length} (a : Fin (C.size i))
    (b : Fin (C.size j)) (h : C.index i a < C.index j b) : i ≤ j := by
  have := blockIndex_monotone C h.le
  simpa only [blockIndex_index] using this

/-- The inversion roots of `τ = B.blockPermutation σ⁻¹`, in block coordinates of `σB`: the
positions in blocks `i < j` of `σB` with `σ⁻¹ j < σ⁻¹ i`. -/
theorem isInversionRoot_index_iff {i j : Fin B.length}
    (a : Fin ((permutedShape B σ).size i)) (b : Fin ((permutedShape B σ).size j)) :
    IsInversionRoot (B.blockPermutation σ⁻¹)
        ((permutedShape B σ).index i a, (permutedShape B σ).index j b) ↔
      i < j ∧ σ⁻¹ j < σ⁻¹ i := by
  set C := permutedShape B σ with hC
  unfold IsInversionRoot
  simp only
  rw [blockPermutation_inv_index, blockPermutation_inv_index]
  constructor
  · rintro ⟨h1, h2⟩
    have hij : i ≤ j := le_of_index_lt C a b h1
    have hji : σ⁻¹ j ≤ σ⁻¹ i := le_of_index_lt B b a h2
    rcases hij.lt_or_eq with hij | rfl
    · refine ⟨hij, hji.lt_of_ne fun he => hij.ne (σ⁻¹.injective he).symm⟩
    · exfalso
      have h1' : a < b := (index_strictMono C i).lt_iff_lt.mp h1
      have h2' : b < a := (index_strictMono B (σ⁻¹ i)).lt_iff_lt.mp h2
      exact lt_asymm h1' h2'
  · rintro ⟨h1, h2⟩
    exact ⟨C.index_lt_index_of_block_lt h1 a b, B.index_lt_index_of_block_lt h2 b a⟩

/-- Coordinates in one block of `σB` never form an inversion root of `τ`. -/
theorem not_isInversionRoot_of_blockIndex_eq {x y : Fin N}
    (h : blockIndex (permutedShape B σ) x = blockIndex (permutedShape B σ) y) :
    ¬IsInversionRoot (B.blockPermutation σ⁻¹) (x, y) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective y
  change blockIndex _ ((permutedShape B σ).index i a) =
    blockIndex _ ((permutedShape B σ).index j b) at h
  rw [blockIndex_index, blockIndex_index] at h
  subst h
  exact fun h' => lt_irrefl _ ((isInversionRoot_index_iff B σ (i := i) (j := i) a b).mp h').1

/-- An inversion root of `τ` is increasing in the blocks of `σB`. -/
theorem blockIndex_lt_of_isInversionRoot {x y : Fin N}
    (h : IsInversionRoot (B.blockPermutation σ⁻¹) (x, y)) :
    blockIndex (permutedShape B σ) x < blockIndex (permutedShape B σ) y := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective y
  change IsInversionRoot _ ((permutedShape B σ).index i a, (permutedShape B σ).index j b) at h
  change blockIndex _ ((permutedShape B σ).index i a) <
    blockIndex _ ((permutedShape B σ).index j b)
  have h' := ((isInversionRoot_index_iff B σ (i := i) (j := j) a b).mp h).1
  rw [blockIndex_index, blockIndex_index]
  exact h'

end InversionRoots

/-! ### Matrix entries of the Weyl conjugations -/

section Entries

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

/-- The diagonal entry `(-1)^{d_j(τ)}` of the Tits sign. -/
abbrev titsSignEntry {n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin n) : F.Carrier :=
  (-1 : F.Carrier) ^ titsExponent τ j

theorem titsSignEntry_mul_self {n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    titsSignEntry F τ j * titsSignEntry F τ j = 1 := by
  rw [← mul_pow]
  simp

/-- Conjugation by the Tits sign multiplies the entry at `(a, b)` by both signs. -/
theorem titsSign_conj_entry {n : ℕ} (τ : Equiv.Perm (Fin n)) (g : GeneralLinear n F.Carrier)
    (a b : Fin n) :
    (titsSign F τ * g * (titsSign F τ)⁻¹) a b =
      titsSignEntry F τ a * g a b * titsSignEntry F τ b := by
  change (Matrix.diagonal (titsSignEntry F τ) * (g : Matrix (Fin n) (Fin n) F.Carrier) *
    Matrix.diagonal (titsSignEntry F τ)) a b = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Conjugation by the inverse Tits sign multiplies the entry at `(a, b)` by both signs. -/
theorem titsSign_inv_conj_entry {n : ℕ} (τ : Equiv.Perm (Fin n))
    (g : GeneralLinear n F.Carrier) (a b : Fin n) :
    ((titsSign F τ)⁻¹ * g * titsSign F τ) a b =
      titsSignEntry F τ a * g a b * titsSignEntry F τ b := by
  change (Matrix.diagonal (titsSignEntry F τ) * (g : Matrix (Fin n) (Fin n) F.Carrier) *
    Matrix.diagonal (titsSignEntry F τ)) a b = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The entries of `w_σ g w_σ⁻¹`: those of `g` at `(τ⁻¹ i, τ⁻¹ j)`, up to sign. -/
theorem weylRepresentative_conj_entry (g : GeneralLinear N F.Carrier) (i j : Fin N) :
    (weylRepresentative (F := F) B σ * g * (weylRepresentative (F := F) B σ)⁻¹ :
      GeneralLinear N F.Carrier) i j =
      titsSignEntry F (B.blockPermutation σ⁻¹) ((B.blockPermutation σ⁻¹)⁻¹ i) *
        g ((B.blockPermutation σ⁻¹)⁻¹ i) ((B.blockPermutation σ⁻¹)⁻¹ j) *
          titsSignEntry F (B.blockPermutation σ⁻¹) ((B.blockPermutation σ⁻¹)⁻¹ j) := by
  have e : weylRepresentative (F := F) B σ * g * (weylRepresentative (F := F) B σ)⁻¹ =
      permutation N F.Carrier (B.blockPermutation σ⁻¹) *
        (titsSign F (B.blockPermutation σ⁻¹) * g * (titsSign F (B.blockPermutation σ⁻¹))⁻¹) *
          (permutation N F.Carrier (B.blockPermutation σ⁻¹))⁻¹ := by
    change titsLift F _ * g * (titsLift F _)⁻¹ = _
    unfold titsLift
    group
  rw [e, permutation_conjugate_entry, titsSign_conj_entry]

/-- The entries of `w_σ⁻¹ g w_σ`: those of `g` at `(τ a, τ b)`, up to sign. -/
theorem weylRepresentative_inv_conj_entry (g : GeneralLinear N F.Carrier) (a b : Fin N) :
    ((weylRepresentative (F := F) B σ)⁻¹ * g * weylRepresentative (F := F) B σ :
      GeneralLinear N F.Carrier) a b =
      titsSignEntry F (B.blockPermutation σ⁻¹) a *
        g (B.blockPermutation σ⁻¹ a) (B.blockPermutation σ⁻¹ b) *
          titsSignEntry F (B.blockPermutation σ⁻¹) b := by
  have e : (weylRepresentative (F := F) B σ)⁻¹ * g * weylRepresentative (F := F) B σ =
      (titsSign F (B.blockPermutation σ⁻¹))⁻¹ *
        (permutation N F.Carrier (B.blockPermutation σ⁻¹)⁻¹ * g *
          (permutation N F.Carrier (B.blockPermutation σ⁻¹)⁻¹)⁻¹) *
          titsSign F (B.blockPermutation σ⁻¹) := by
    change (titsLift F _)⁻¹ * g * titsLift F _ = _
    unfold titsLift
    rw [← permutation_inv]
    group
  rw [e, titsSign_inv_conj_entry, permutation_conjugate_entry, inv_inv]

/-- The coordinate permutation moves block `j` of `B` onto block `σ j` of `σB`. -/
theorem blockIndex_blockPermutation_inv' (a : Fin N) :
    blockIndex (permutedShape B σ) (B.blockPermutation σ⁻¹ a) = σ (blockIndex B a) :=
  CuspidalSupport.blockIndex_blockPermutation B σ⁻¹ a

/-- The inversion subgroup `N_σ = U₀ ∩ τ U₀⁻ τ⁻¹` lies in the block radical `U_{σB}`. -/
theorem inversionUnipotent_le_unipotentSubgroup :
    inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹) ≤
      (permutedShape B σ).unipotentSubgroup F.Carrier := by
  intro n hn
  rw [mem_unipotent_iff_blockIndex]
  refine ⟨?_, fun x y hxy =>
    inversionUnipotent_entry_eq hn (not_isInversionRoot_of_blockIndex_eq B σ hxy)⟩
  rw [mem_parabolic_iff_blockIndex]
  intro x y hyx
  have hnot : ¬IsInversionRoot (B.blockPermutation σ⁻¹) (x, y) := fun h =>
    lt_asymm hyx (blockIndex_lt_of_isInversionRoot B σ h)
  rw [inversionUnipotent_entry_eq hn hnot, ite_eq_right]
  rintro rfl
  exact lt_irrefl _ hyx

/-- Membership in `U' = w_σ⁻¹ U_{σB} w_σ`. -/
theorem mem_targetRadical_iff (x : GeneralLinear N F.Carrier) :
    x ∈ targetRadical F B σ ↔
      weylRepresentative (F := F) B σ * x * (weylRepresentative (F := F) B σ)⁻¹ ∈
        (permutedShape B σ).unipotentSubgroup F.Carrier := by
  rw [targetRadical_eq, mem_conjugateSubgroup, inv_inv]

/-- For the coordinate permutation `τ = B.blockPermutation σ⁻¹`, conjugation by `w_σ⁻¹`
sends `U⁺_{τ⁻¹} ∩ U_{σB}` into the block radical `U` of `P_B`. -/
theorem inv_conj_mem_unipotentSubgroup {a : GeneralLinear N F.Carrier}
    (ha : a ∈ permutationUnipotentPlus N F.Carrier (B.blockPermutation σ⁻¹)⁻¹)
    (haC : a ∈ (permutedShape B σ).unipotentSubgroup F.Carrier) :
    (weylRepresentative (F := F) B σ)⁻¹ * a * weylRepresentative (F := F) B σ ∈
      B.unipotentSubgroup F.Carrier := by
  rw [mem_permutationUnipotentPlus_iff_entries] at ha
  rw [mem_unipotent_iff_blockIndex] at haC ⊢
  refine ⟨?_, fun x y hxy => ?_⟩
  · rw [mem_parabolic_iff_blockIndex]
    intro x y hyx
    rw [weylRepresentative_inv_conj_entry]
    have hlt : y < x := lt_of_not_ge fun hxy => (not_le.mpr hyx) (blockIndex_monotone B hxy)
    rw [ha.2 _ _ (by simpa only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using hlt),
      mul_zero, zero_mul]
  · rw [weylRepresentative_inv_conj_entry, haC.2 _ _ (by
      rw [blockIndex_blockPermutation_inv', blockIndex_blockPermutation_inv', hxy])]
    by_cases h : x = y
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, titsSignEntry_mul_self]
    · rw [ite_eq_right ((B.blockPermutation σ⁻¹).injective.ne h), ite_eq_right h, mul_zero,
        zero_mul]

/-- Conjugation by `w_σ` sends the radical intersection `U ∩ U'` into
`U⁺_{τ⁻¹} = U₀ ∩ τ U₀ τ⁻¹`, where `τ = B.blockPermutation σ⁻¹` is the coordinate permutation
and `U₀` is the full upper unipotent subgroup. -/
theorem conj_mem_permutationUnipotentPlus {h : GeneralLinear N F.Carrier}
    (hU : h ∈ B.unipotentSubgroup F.Carrier) (hU' : h ∈ targetRadical F B σ) :
    weylRepresentative (F := F) B σ * h * (weylRepresentative (F := F) B σ)⁻¹ ∈
      permutationUnipotentPlus N F.Carrier (B.blockPermutation σ⁻¹)⁻¹ := by
  rw [mem_permutationUnipotentPlus_iff_entries]
  refine ⟨(permutedShape B σ).unipotentSubgroup_le_upperUnipotent
    ((mem_targetRadical_iff F B σ h).mp hU'), fun i j hji => ?_⟩
  rw [weylRepresentative_conj_entry, (B.unipotentSubgroup_le_upperUnipotent hU).1 hji,
    mul_zero, zero_mul]

end Entries

/-! ### The inversion coordinates as inversion roots -/

section Coordinates

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The inversion coordinates as pairs of block positions of `σB`. -/
def inversionCoordinatesPairEquiv : InversionCoordinates B σ ≃
    {q : (permutedShape B σ).Index × (permutedShape B σ).Index //
      q.1.1 < q.2.1 ∧ σ⁻¹ q.2.1 < σ⁻¹ q.1.1} where
  toFun := fun ⟨⟨⟨(i, j), hij⟩, hσ⟩, (a, b)⟩ => ⟨(⟨i, a⟩, ⟨j, b⟩), hij, hσ⟩
  invFun := fun ⟨(⟨i, a⟩, ⟨j, b⟩), hij, hσ⟩ => ⟨⟨⟨(i, j), hij⟩, hσ⟩, (a, b)⟩
  left_inv := fun ⟨⟨⟨(_, _), _⟩, _⟩, (_, _)⟩ => rfl
  right_inv := fun ⟨(⟨_, _⟩, ⟨_, _⟩), _, _⟩ => rfl

/-- The inversion coordinates of `N_σ` are the inversion roots of `τ = B.blockPermutation σ⁻¹`. -/
def inversionCoordinatesEquiv :
    InversionCoordinates B σ ≃ InversionRoot (B.blockPermutation σ⁻¹) :=
  (inversionCoordinatesPairEquiv B σ).trans
    (((permutedShape B σ).indexEquiv.prodCongr (permutedShape B σ).indexEquiv).subtypeEquiv
      fun ⟨⟨i, a⟩, ⟨j, b⟩⟩ => (isInversionRoot_index_iff B σ (i := i) (j := j) a b).symm)

theorem inversionCoordinatesEquiv_apply (i j : Fin B.length) (hij : i < j)
    (hσ : σ⁻¹ j < σ⁻¹ i) (a : Fin ((permutedShape B σ).size i))
    (b : Fin ((permutedShape B σ).size j)) :
    (inversionCoordinatesEquiv B σ ⟨⟨⟨(i, j), hij⟩, hσ⟩, (a, b)⟩).val =
      ((permutedShape B σ).index i a, (permutedShape B σ).index j b) :=
  rfl

end Coordinates

/-! ### The quotient chart -/

section Chart

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance quotientMeasureFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance quotientMeasureFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance quotientMeasureFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance quotientMeasureFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance quotientMeasureFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance quotientMeasureFieldSecondCountable : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier
local instance quotientMeasureGLLocallyCompact (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The Library's `inversionRadical`, read through the inversion coordinates of
`τ = B.blockPermutation σ⁻¹`, is the element of `N_σ = U₀ ∩ τ U₀⁻ τ⁻¹` with these coordinates. -/
theorem inversionRadical_eq (X : InversionRoot (B.blockPermutation σ⁻¹) → F.Carrier) :
    inversionRadical B σ (fun c => X (inversionCoordinatesEquiv B σ c)) =
      ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm X).val := by
  refine Matrix.GeneralLinearGroup.ext fun x y => ?_
  obtain ⟨⟨i, a⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective y
  change (permutedShape B σ).radicalMatrix F.Carrier _ ((permutedShape B σ).index i a)
      ((permutedShape B σ).index j b) =
    ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm X).val ((permutedShape B σ).index i a)
      ((permutedShape B σ).index j b)
  rw [inversionCoordinates_symm_entry]
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ((permutedShape B σ).radicalMatrix_apply_upper F.Carrier _ hij a b).trans ?_
    by_cases hσ : σ⁻¹ j < σ⁻¹ i
    · have hr := (isInversionRoot_index_iff B σ (i := i) (j := j) a b).mpr ⟨hij, hσ⟩
      rw [dite_eq_left hr]
      simp only [dite_eq_left hσ]
      rfl
    · have hr : ¬IsInversionRoot (B.blockPermutation σ⁻¹)
          ((permutedShape B σ).index i a, (permutedShape B σ).index j b) :=
        fun h => hσ ((isInversionRoot_index_iff B σ (i := i) (j := j) a b).mp h).2
      rw [dite_eq_right hr,
        ite_eq_right ((permutedShape B σ).index_lt_index_of_block_lt hij a b).ne]
      exact dite_eq_right hσ
  · refine ((permutedShape B σ).radicalMatrix_apply_same F.Carrier _ i a b).trans ?_
    rw [dite_eq_right fun h =>
      lt_irrefl i ((isInversionRoot_index_iff B σ (i := i) (j := i) a b).mp h).1]
    simp only [(index_strictMono (permutedShape B σ) i).injective.eq_iff]
  · refine ((permutedShape B σ).radicalMatrix_apply_lower F.Carrier _ hji a b).trans ?_
    rw [dite_eq_right fun h =>
        lt_asymm hji ((isInversionRoot_index_iff B σ (i := i) (j := j) a b).mp h).1,
      ite_eq_right ((permutedShape B σ).index_lt_index_of_block_lt hji b a).ne']

/-- `n ↦ w_σ⁻¹ n w_σ`, from `N_σ` into `U' = w_σ⁻¹ U_{σB} w_σ`. -/
def inversionSection :
    inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹) →* targetRadical F B σ where
  toFun n := ⟨(MulAut.conj (weylRepresentative (F := F) B σ)⁻¹) n.val,
    Subgroup.mem_map_of_mem _ (inversionUnipotent_le_unipotentSubgroup F B σ n.2)⟩
  map_one' := Subtype.ext (map_one (MulAut.conj (weylRepresentative (F := F) B σ)⁻¹))
  map_mul' a b :=
    Subtype.ext (map_mul (MulAut.conj (weylRepresentative (F := F) B σ)⁻¹) a.val b.val)

theorem continuous_inversionSection : Continuous (inversionSection F B σ) := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun n : inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹) =>
    (weylRepresentative (F := F) B σ)⁻¹ * n.val * (weylRepresentative (F := F) B σ)⁻¹⁻¹
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

/-- `w_σ u' w_σ⁻¹ ∈ U_{σB}` for `u' ∈ U'`, as an upper unipotent matrix. -/
def conjUpper (u' : targetRadical F B σ) : upperUnipotent N F.Carrier :=
  ⟨weylRepresentative (F := F) B σ * u'.val * (weylRepresentative (F := F) B σ)⁻¹,
    (permutedShape B σ).unipotentSubgroup_le_upperUnipotent
      ((mem_targetRadical_iff F B σ u'.val).mp u'.2)⟩

theorem continuous_conjUpper : Continuous (conjUpper F B σ) := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun u' : targetRadical F B σ =>
    weylRepresentative (F := F) B σ * u'.val * (weylRepresentative (F := F) B σ)⁻¹
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

/-- The ordered multiplication factorization `U₀ = U⁺_{τ⁻¹} U⁻_{τ⁻¹}` of the full upper
unipotent group, where `U⁻_{τ⁻¹} = N_σ`. -/
def upperFactorization :
    (permutationUnipotentPlus N F.Carrier (B.blockPermutation σ⁻¹)⁻¹ ×
      inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) ≃ₜ upperUnipotent N F.Carrier :=
  Classical.choose (upperUnipotentFactorization F.Carrier N (B.blockPermutation σ⁻¹)⁻¹)

theorem upperFactorization_apply
    (x : permutationUnipotentPlus N F.Carrier (B.blockPermutation σ⁻¹)⁻¹ ×
      inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) :
    (upperFactorization F B σ x).val = x.1.val * x.2.val :=
  Classical.choose_spec (upperUnipotentFactorization F.Carrier N (B.blockPermutation σ⁻¹)⁻¹) x

/-- The first factor of `w_σ u' w_σ⁻¹` lies in `U_{σB}`. -/
theorem upperFactorization_symm_fst_mem (u' : targetRadical F B σ) :
    ((upperFactorization F B σ).symm (conjUpper F B σ u')).1.val ∈
      (permutedShape B σ).unipotentSubgroup F.Carrier := by
  have h := upperFactorization_apply F B σ
    ((upperFactorization F B σ).symm (conjUpper F B σ u'))
  rw [Homeomorph.apply_symm_apply] at h
  have hv : (conjUpper F B σ u').val ∈ (permutedShape B σ).unipotentSubgroup F.Carrier :=
    (mem_targetRadical_iff F B σ u'.val).mp u'.2
  have hm := inversionUnipotent_le_unipotentSubgroup F B σ
    ((upperFactorization F B σ).symm (conjUpper F B σ u')).2.2
  have e : ((upperFactorization F B σ).symm (conjUpper F B σ u')).1.val =
      (conjUpper F B σ u').val *
        (((upperFactorization F B σ).symm (conjUpper F B σ u')).2.val)⁻¹ := by
    rw [h, mul_inv_cancel_right]
  rw [e]
  exact mul_mem hv (inv_mem hm)

/-- The `U ∩ U'` factor of `u' ∈ U'`: `w_σ⁻¹ u⁺ w_σ` for the first factor `u⁺` of
`w_σ u' w_σ⁻¹`. -/
def chartIntersection (u' : targetRadical F B σ) :
    (B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ) :=
  ⟨⟨(MulAut.conj (weylRepresentative (F := F) B σ)⁻¹)
      ((upperFactorization F B σ).symm (conjUpper F B σ u')).1.val,
    Subgroup.mem_map_of_mem _ (upperFactorization_symm_fst_mem F B σ u')⟩, by
    rw [Subgroup.mem_subgroupOf]
    change (weylRepresentative (F := F) B σ)⁻¹ *
      ((upperFactorization F B σ).symm (conjUpper F B σ u')).1.val *
        (weylRepresentative (F := F) B σ)⁻¹⁻¹ ∈ _
    rw [inv_inv]
    exact inv_conj_mem_unipotentSubgroup F B σ
      ((upperFactorization F B σ).symm (conjUpper F B σ u')).1.2
      (upperFactorization_symm_fst_mem F B σ u')⟩

theorem upperFactorization_symm_conjUpper
    (h : (B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ))
    (n : inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) :
    (upperFactorization F B σ).symm (conjUpper F B σ (h.val * inversionSection F B σ n)) =
      (⟨weylRepresentative (F := F) B σ * h.val.val * (weylRepresentative (F := F) B σ)⁻¹,
        conj_mem_permutationUnipotentPlus F B σ h.2 h.val.2⟩, n) := by
  rw [Homeomorph.symm_apply_eq]
  apply Subtype.ext
  rw [upperFactorization_apply]
  change weylRepresentative (F := F) B σ * (h.val.val *
      ((MulAut.conj (weylRepresentative (F := F) B σ)⁻¹) n.val)) *
      (weylRepresentative (F := F) B σ)⁻¹ =
    weylRepresentative (F := F) B σ * h.val.val * (weylRepresentative (F := F) B σ)⁻¹ * n.val
  rw [MulAut.conj_apply]
  group

/-- The ordered factorization `(U ∩ U') × N_σ ≃ₜ U'`, `(h, n) ↦ h · w_σ⁻¹ n w_σ`. -/
def intersectionChart :
    ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ) ×
      inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) ≃ₜ targetRadical F B σ where
  toFun p := p.1.val * inversionSection F B σ p.2
  invFun u' :=
    (chartIntersection F B σ u', ((upperFactorization F B σ).symm (conjUpper F B σ u')).2)
  left_inv := by
    rintro ⟨h, n⟩
    have key := upperFactorization_symm_conjUpper F B σ h n
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
    · change (MulAut.conj (weylRepresentative (F := F) B σ)⁻¹)
        ((upperFactorization F B σ).symm
          (conjUpper F B σ (h.val * inversionSection F B σ n))).1.val = h.val.val
      rw [key, MulAut.conj_apply]
      change (weylRepresentative (F := F) B σ)⁻¹ * (weylRepresentative (F := F) B σ * h.val.val *
        (weylRepresentative (F := F) B σ)⁻¹) * (weylRepresentative (F := F) B σ)⁻¹⁻¹ = h.val.val
      group
    · change ((upperFactorization F B σ).symm
        (conjUpper F B σ (h.val * inversionSection F B σ n))).2 = n
      rw [key]
  right_inv u' := by
    apply Subtype.ext
    have h := upperFactorization_apply F B σ
      ((upperFactorization F B σ).symm (conjUpper F B σ u'))
    rw [Homeomorph.apply_symm_apply] at h
    change (MulAut.conj (weylRepresentative (F := F) B σ)⁻¹)
        ((upperFactorization F B σ).symm (conjUpper F B σ u')).1.val *
      (MulAut.conj (weylRepresentative (F := F) B σ)⁻¹)
        ((upperFactorization F B σ).symm (conjUpper F B σ u')).2.val = u'.val
    rw [← map_mul (MulAut.conj (weylRepresentative (F := F) B σ)⁻¹), ← h, MulAut.conj_apply]
    change (weylRepresentative (F := F) B σ)⁻¹ * (weylRepresentative (F := F) B σ * u'.val *
      (weylRepresentative (F := F) B σ)⁻¹) * (weylRepresentative (F := F) B σ)⁻¹⁻¹ = u'.val
    group
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_inversionSection F B σ).comp continuous_snd)
  continuous_invFun := by
    have hq : Continuous fun u' : targetRadical F B σ =>
        (upperFactorization F B σ).symm (conjUpper F B σ u') :=
      (upperFactorization F B σ).symm.continuous.comp (continuous_conjUpper F B σ)
    refine Continuous.prodMk ?_ (continuous_snd.comp hq)
    refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
    change Continuous fun u' : targetRadical F B σ =>
      (weylRepresentative (F := F) B σ)⁻¹ *
        ((upperFactorization F B σ).symm (conjUpper F B σ u')).1.val *
          (weylRepresentative (F := F) B σ)⁻¹⁻¹
    exact (continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp hq))).mul
      continuous_const

theorem intersectionChart_apply
    (p : (B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ) ×
      inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) :
    intersectionChart F B σ p = p.1.val * inversionSection F B σ p.2 :=
  rfl

/-- The chart `N_σ ≃ₜ (U ∩ U') \ U'`, `n ↦ (U ∩ U') w_σ⁻¹ n w_σ`. -/
def inversionQuotientChart : inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹) ≃ₜ
    Plancherel.StandardIntertwining.QuotientSpace (U := B.unipotentSubgroup F.Carrier)
      (targetRadical F B σ) :=
  QuotientIntegration.factorQuotientHomeomorph _ (inversionSection F B σ)
    (intersectionChart F B σ) (intersectionChart_apply F B σ)

theorem inversionQuotientChart_apply (n : inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) :
    inversionQuotientChart F B σ n = Quotient.mk _ (inversionSection F B σ n) :=
  rfl

/-- The Library's `inversionQuotientPoint` is the chart applied to the element of `N_σ` with
the given inversion coordinates. -/
theorem inversionQuotientPoint_eq (x : InversionCoordinates B σ → F.Carrier) :
    inversionQuotientPoint B σ x = inversionQuotientChart F B σ
      ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm
        (fun r => x ((inversionCoordinatesEquiv B σ).symm r))) := by
  rw [inversionQuotientChart_apply]
  unfold inversionQuotientPoint Induction.quotientMap
  congr 1
  apply Subtype.ext
  change (MulAut.conj (weylRepresentative (F := F) B σ)⁻¹) (inversionRadical B σ x) =
    (MulAut.conj (weylRepresentative (F := F) B σ)⁻¹)
      ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm
        (fun r => x ((inversionCoordinatesEquiv B σ).symm r))).val
  rw [← inversionRadical_eq F B σ]
  simp only [Equiv.symm_apply_apply]

/-! ### Compatibility of the inversion measure -/

/-- The inversion measure is the image, under the chart `N_σ ≃ₜ (U ∩ U') \ U'`, of the image of
the product measure under the inverse inversion coordinates. -/
theorem inversionMeasure_eq_map [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μ : Measure F.Carrier) [SigmaFinite μ] :
    letI : MeasurableSpace (Plancherel.StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
    letI : MeasurableSpace (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) := borel _
    inversionMeasure F.canonicalTopologicalData B μ σ =
      Measure.map (inversionQuotientChart F B σ)
        (Measure.map (inversionCoordinates (B.blockPermutation σ⁻¹)).symm
          (Measure.pi fun _ => μ)) := by
  let _ : MeasurableSpace (Plancherel.StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
  have _ : BorelSpace (Plancherel.StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩
  let _ : MeasurableSpace (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) := borel _
  have _ : BorelSpace (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) := ⟨rfl⟩
  let Ψ := MeasurableEquiv.arrowCongr' (inversionCoordinatesEquiv B σ)
    (MeasurableEquiv.refl F.Carrier)
  have hΨ : MeasurePreserving Ψ (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
    measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) (inversionCoordinatesEquiv B σ)
      (MeasurableEquiv.refl F.Carrier) (fun _ => MeasurePreserving.id μ)
  have hpt : inversionQuotientPoint B σ = (inversionQuotientChart F B σ) ∘
      (inversionCoordinates (B.blockPermutation σ⁻¹)).symm ∘ Ψ := by
    funext x
    exact inversionQuotientPoint_eq F B σ x
  change Measure.map (inversionQuotientPoint B σ) (Measure.pi fun _ => μ) = _
  rw [hpt, ← Measure.map_map (inversionQuotientChart F B σ).continuous.measurable
      ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm.continuous.measurable.comp
        Ψ.measurable),
    ← Measure.map_map (inversionCoordinates (B.blockPermutation σ⁻¹)).symm.continuous.measurable
      Ψ.measurable, hΨ.map_eq]

/-- **The inversion measure is a compatible quotient measure.** For every additive Haar
measure `μ` on `F`, the Library's `inversionMeasure` on `(U ∩ U') \ U'` is compatible with
regular two-sided Haar measures on `U'` and on `U ∩ U'` (Borel structures throughout). -/
theorem exists_isCompatible_inversionMeasure [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] :
    letI : MeasurableSpace (targetRadical F B σ) := borel _
    haveI : BorelSpace (targetRadical F B σ) := ⟨rfl⟩
    letI : MeasurableSpace
      ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := borel _
    haveI : BorelSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := ⟨rfl⟩
    letI : MeasurableSpace (Plancherel.StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
    haveI : BorelSpace (Plancherel.StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩
    ∃ (μU' : Measure (targetRadical F B σ))
      (μI : Measure ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)))
      (_ : IsHaarMeasure μU') (_ : μU'.Regular) (_ : IsMulRightInvariant μU')
      (_ : IsHaarMeasure μI) (_ : μI.Regular) (_ : IsMulRightInvariant μI),
      QuotientIntegration.IsCompatible _ μU' μI
        (inversionMeasure F.canonicalTopologicalData B μ σ) := by
  let _ : MeasurableSpace (targetRadical F B σ) := borel _
  have _ : BorelSpace (targetRadical F B σ) := ⟨rfl⟩
  let _ : MeasurableSpace
    ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := borel _
  have _ : BorelSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := ⟨rfl⟩
  let _ : MeasurableSpace (Plancherel.StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
  have _ : BorelSpace (Plancherel.StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩
  let _ : MeasurableSpace (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) := borel _
  have _ : BorelSpace (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) := ⟨rfl⟩
  have _ : LocallyCompactSpace (targetRadical F B σ) :=
    (isClosed_targetRadical F B σ).locallyCompactSpace
  have _ : LocallyCompactSpace (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) :=
    (inversionCoordinates (B.blockPermutation σ⁻¹)).isOpenEmbedding.locallyCompactSpace
  have _ : SecondCountableTopology (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) :=
    (inversionCoordinates (B.blockPermutation σ⁻¹)).isEmbedding.secondCountableTopology
  have hH : IsClosed (((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ) :
      Subgroup (targetRadical F B σ)) : Set (targetRadical F B σ)) :=
    (B.isClosed_unipotentSubgroup F.Carrier).preimage continuous_subtype_val
  have hlim : Jacquet.Localization.IsLimitOfCompactSubgroups (targetRadical F B σ) := by
    rw [targetRadical_eq]
    exact isLimitOfCompactSubgroups_conjugateSubgroup _
      (unipotentSubgroup_isLimitOfCompactSubgroups F _)
  obtain ⟨μG, μH, ν, hG1, hG2, hG3, hH1, hH2, hH3, hν⟩ :=
    QuotientIntegration.exists_isCompatible_of_compactOpenCover
      (QuotientIntegration.exists_compact_openSubgroup_mem hlim) _ hH
  let μX : Measure (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) :=
    Measure.map (inversionCoordinates (B.blockPermutation σ⁻¹)).symm
      (Measure.pi fun _ => μ)
  have _ : IsMulRightInvariant μX :=
    isMulRightInvariant_map_inversionCoordinates_symm μ (B.blockPermutation σ⁻¹)
  have _ : IsFiniteMeasureOnCompacts μX := IsFiniteMeasureOnCompacts.map _ _
  have _ : μX.IsOpenPosMeasure :=
    (inversionCoordinates (B.blockPermutation σ⁻¹)).symm.continuous.isOpenPosMeasure_map
      (inversionCoordinates (B.blockPermutation σ⁻¹)).symm.surjective
  obtain ⟨c, hc, hνc⟩ := hν.exists_eq_smul_map_factorQuotientHomeomorph
    (inversionSection F B σ) (intersectionChart F B σ) (intersectionChart_apply F B σ) μX
  have hinv : inversionMeasure F.canonicalTopologicalData B μ σ =
      Measure.map (inversionQuotientChart F B σ) μX :=
    inversionMeasure_eq_map F B σ μ
  have hν' : c⁻¹ • ν = Measure.map (inversionQuotientChart F B σ) μX := by
    rw [hνc, smul_smul, inv_mul_cancel₀ hc, one_smul]
    try rfl
  refine ⟨c⁻¹ • μG, μH, IsHaarMeasure.nnreal_smul μG (inv_ne_zero hc), inferInstance,
    inferInstance, hH1, hH2, hH3, ?_⟩
  rw [hinv, ← hν']
  exact hν.smul_ambient (inv_ne_zero hc)

end Chart

end Langlands.NormalizedIntertwining.Unnormalized
