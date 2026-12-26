import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviTempered
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactorParameters

/-!
# Bounded parameters of the blocks of tempered archimedean Levi representations

An irreducible unitary representation `π` of a standard Levi subgroup
`∏_k GL_{width k}(E) × G_{n - c.last}` of real or complex `Sp_{2n}` or `SO_{2n+1}` that is
tempered has irreducible unitary tempered blocks `τ_k` and residual factor `σ`
(`IsIrreducibleUnitaryTempered`). Under `ArchimedeanGLFactor.TemperedGLParameterStatement`
(bounded Langlands parameters of irreducible unitary tempered representations of `GL_n(ℝ)` and
`GL_n(ℂ)`), every block has a bounded Langlands parameter. The same holds for the standard Levi
subgroups `∏_k GL_{width k}(ℂ) × U_{size b (n - c.last)}` of the quasi-split real unitary
groups (section `Unitary`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Archimedean MeasureTheory
open Langlands.Shimura Langlands.Shimura.KottwitzDual SplitBC
open Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
open Langlands.Endoscopy.Real (conjAe_mul_self)

universe u v w

section General

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `σ` is irreducible, unitary and tempered for every Haar measure on the zero group `⁰G` of
the real reductive structure `R`. -/
def IsIrreducibleUnitaryTempered (R : RealReductiveGroup 𝔸 G)
    (σ : HilbertRepresentation.{u, v} G) : Prop :=
  σ.IsUnitary ∧ σ.IsIrreducible ∧
    ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (ν : Measure R.zeroGroup),
      ν.IsHaarMeasure → IsTempered R σ ν

end General

variable (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)

/-- **Blocks of a tempered real Levi representation.** Let `π` be an irreducible unitary
representation of the standard Levi subgroup `∏_k GL_{width k}(ℝ) × G_{n - c.last}` of real
`Sp_{2n}` or `SO_{2n+1}`, tempered for a Haar measure on its zero group, with block model
`τ, σ`. Then every `τ k` and `σ` is irreducible, unitary and tempered, and, under
`TemperedGLParameterStatement`, every `τ k` has a bounded Langlands parameter. -/
theorem bcReal_blocks_of_isTempered (hGL : TemperedGLParameterStatement.{v})
    {π : HilbertRepresentation.{0, w}
      (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviSubgroup}
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    {τ : ∀ k : c.ends, HilbertRepresentation.{0, v}
      (Matrix.GeneralLinearGroup (Fin (c.width k)) ℝ)}
    {σ : HilbertRepresentation.{0, v} (points b (n - c.last) ℝ)}
    (hB : IsHilbertBlockModel _ _ (bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) c) π τ σ)
    [MeasurableSpace (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.zeroGroup]
    [BorelSpace (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.zeroGroup]
    (μ : Measure (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup π μ) :
    (∀ k, IsIrreducibleUnitaryTempered (glReal (c.width k)) (τ k) ∧
      ∃ ds, IsRealHilbertParameter (τ k) ds ∧ IsBoundedReal ds) ∧
    IsIrreducibleUnitaryTempered (bcReal b (n - c.last)) σ := by
  have : Nontrivial π.Space := hπi.1
  obtain ⟨R⟩ := id hB
  have : Nontrivial (leviPullback _ _ (bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) c)
    π).Space := hπi.1
  have hpu := isUnitary_leviPullback _ _ (bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) c) hπu
  have hpi := isIrreducible_leviPullback _ _
    (bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) c) hπi
  obtain ⟨hτ, hσ⟩ := bcReal_isTempered_factors b c hB μ hπ
  refine ⟨fun k => ⟨⟨R.isUnitary_factor hpu (some k), R.isIrreducible_factor hpi (some k),
    hτ k⟩, ?_⟩, R.isUnitary_factor hpu none, R.isIrreducible_factor hpi none, hσ⟩
  let : MeasurableSpace (glReal (c.width k)).zeroGroup := borel _
  have : BorelSpace (glReal (c.width k)).zeroGroup := ⟨rfl⟩
  have := (glReal (c.width k)).locallyCompactSpace_zeroGroup
  exact hGL.1 _ (τ k) (R.isUnitary_factor hpu (some k)) (R.isIrreducible_factor hpi (some k))
    Measure.haar inferInstance (hτ k Measure.haar inferInstance)

/-- **Blocks of a tempered complex Levi representation.** The complex counterpart of
`bcReal_blocks_of_isTempered`, for the blocks `GL_{width k}(ℂ)` and the residual group of
complex `Sp_{2n}` or `SO_{2n+1}`. -/
theorem bcComplex_blocks_of_isTempered (hGL : TemperedGLParameterStatement.{v})
    {π : HilbertRepresentation.{0, w}
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviSubgroup}
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    {τ : ∀ k : c.ends, HilbertRepresentation.{0, v}
      (Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ)}
    {σ : HilbertRepresentation.{0, v} (points b (n - c.last) ℂ)}
    (hB : IsHilbertBlockModel _ _ (bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c) π τ σ)
    [MeasurableSpace
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.zeroGroup]
    [BorelSpace (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.zeroGroup]
    (μ : Measure
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup π
      μ) :
    (∀ k, IsIrreducibleUnitaryTempered (glComplex (c.width k)) (τ k) ∧
      ∃ ds, IsComplexHilbertParameter (τ k) ds ∧ IsBoundedComplex ds) ∧
    IsIrreducibleUnitaryTempered (bcComplex b (n - c.last)) σ := by
  have : Nontrivial π.Space := hπi.1
  obtain ⟨R⟩ := id hB
  have : Nontrivial (leviPullback _ _ (bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c)
    π).Space := hπi.1
  have hpu := isUnitary_leviPullback _ _
    (bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c) hπu
  have hpi := isIrreducible_leviPullback _ _
    (bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c) hπi
  obtain ⟨hτ, hσ⟩ := bcComplex_isTempered_factors b c hB μ hπ
  refine ⟨fun k => ⟨⟨R.isUnitary_factor hpu (some k), R.isIrreducible_factor hpi (some k),
    hτ k⟩, ?_⟩, R.isUnitary_factor hpu none, R.isIrreducible_factor hpi none, hσ⟩
  let : MeasurableSpace (glComplex (c.width k)).zeroGroup := borel _
  have : BorelSpace (glComplex (c.width k)).zeroGroup := ⟨rfl⟩
  have := (glComplex (c.width k)).locallyCompactSpace_zeroGroup
  exact hGL.2 _ (τ k) (R.isUnitary_factor hpu (some k)) (R.isIrreducible_factor hpi (some k))
    Measure.haar inferInstance (hτ k Measure.haar inferInstance)

/-- **Tempered inducing data of real Levi subgroups.** Every irreducible unitary tempered
representation of a standard Levi subgroup of real `Sp_{2n}` or `SO_{2n+1}` is the completed
tensor product of irreducible unitary tempered representations `τ k` of the blocks
`GL_{width k}(ℝ)` and `σ` of the residual group; under `TemperedGLParameterStatement` every
`τ k` has a bounded Langlands parameter. -/
theorem bcReal_exists_temperedBlocks (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0, w}
      (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    [MeasurableSpace (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.zeroGroup]
    [BorelSpace (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.zeroGroup]
    (μ : Measure (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup.zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (bcStandard b n ℝ (isPositive_ofStar_realMatrix _) c).pair.leviGroup π μ) :
    ∃ (τ : ∀ k : c.ends, HilbertRepresentation.{0, w}
        (Matrix.GeneralLinearGroup (Fin (c.width k)) ℝ))
      (σ : HilbertRepresentation.{0, w} (points b (n - c.last) ℝ)),
      IsHilbertBlockModel _ _ (bcLeviEquiv b n ℝ (isPositive_ofStar_realMatrix _) c) π τ σ ∧
      (∀ k, IsIrreducibleUnitaryTempered (glReal (c.width k)) (τ k) ∧
        ∃ ds, IsRealHilbertParameter (τ k) ds ∧ IsBoundedReal ds) ∧
      IsIrreducibleUnitaryTempered (bcReal b (n - c.last)) σ := by
  obtain ⟨τ, σ, -, -, -, hB⟩ := bcReal_exists_isHilbertBlockModel b c π hπu hπi
  exact ⟨τ, σ, hB, bcReal_blocks_of_isTempered b c hGL hπu hπi hB μ hπ⟩

/-- **Tempered inducing data of complex Levi subgroups.** The complex counterpart of
`bcReal_exists_temperedBlocks`. -/
theorem bcComplex_exists_temperedBlocks (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0, w}
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    [MeasurableSpace
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.zeroGroup]
    [BorelSpace (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.zeroGroup]
    (μ : Measure
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup π
      μ) :
    ∃ (τ : ∀ k : c.ends, HilbertRepresentation.{0, w}
        (Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ))
      (σ : HilbertRepresentation.{0, w} (points b (n - c.last) ℂ)),
      IsHilbertBlockModel _ _ (bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c) π τ σ ∧
      (∀ k, IsIrreducibleUnitaryTempered (glComplex (c.width k)) (τ k) ∧
        ∃ ds, IsComplexHilbertParameter (τ k) ds ∧ IsBoundedComplex ds) ∧
      IsIrreducibleUnitaryTempered (bcComplex b (n - c.last)) σ := by
  obtain ⟨τ, σ, -, -, -, hB⟩ := bcComplex_exists_isHilbertBlockModel b c π hπu hπi
  exact ⟨τ, σ, hB, bcComplex_blocks_of_isTempered b c hGL hπu hπi hB μ hπ⟩

section Unitary

open SplitBC.LeviBlocks

/-- **Diagonal blocks of a unitary block-diagonal matrix are unitary.** Let `g` be block
diagonal for a labelling `lab` (entries between indices of different labels vanish), and let
`e` be an injective map onto the indices of label `ℓ`. If `g* g = 1`, then the diagonal block
`g_{e,e}` satisfies `g_{e,e}* g_{e,e} = 1`. -/
theorem star_mul_self_submatrix_eq_one {ι κ K : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [RCLike K] {g : Matrix ι ι K} {lab : ι → ℤ}
    (hg : ∀ i j, lab i ≠ lab j → g i j = 0) {e : κ → ι} (he : Function.Injective e) {ℓ : ℤ}
    (hl : ∀ x, lab (e x) = ℓ) (hs : ∀ i, lab i = ℓ → ∃ x, e x = i) (H : star g * g = 1) :
    star (g.submatrix e e) * g.submatrix e e = 1 := by
  ext x y
  have h := congrFun (congrFun H (e x)) (e y)
  have h1 : (1 : Matrix ι ι K) (e x) (e y) = (1 : Matrix κ κ K) x y := by
    simp only [Matrix.one_apply, he.eq_iff]
  rw [← h1, ← h]
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply]
  refine Fintype.sum_of_injective e he _ _ (fun l hl' => ?_) (fun z => rfl)
  have hne : lab l ≠ lab (e x) := by
    rw [hl x]
    intro hlx
    obtain ⟨z, rfl⟩ := hs l hlx
    exact hl' ⟨z, rfl⟩
  rw [hg l (e x) hne, star_zero, zero_mul]

/-- If the unitary Levi matrix of `(a, h)` satisfies `M* M = 1`, then so do the blocks `a k` and
the residual matrix `h`. -/
theorem insertBlocks_star_mul_self (a : c.Blocks ℂ) (h : GeneralLinear (size b (n - c.last)) ℂ)
    (H : star (QuasiSplitUnitary.Levi.insertBlocks Complex.conjAe conjAe_mul_self b c (a, h) :
        Matrix (Index b n) (Index b n) ℂ) *
      (QuasiSplitUnitary.Levi.insertBlocks Complex.conjAe conjAe_mul_self b c (a, h) :
        Matrix (Index b n) (Index b n) ℂ) = 1) :
    (∀ k, star (a k : Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ) *
      (a k : Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ) = 1) ∧
    star (h : Matrix (Index b (n - c.last)) (Index b (n - c.last)) ℂ) *
      (h : Matrix (Index b (n - c.last)) (Index b (n - c.last)) ℂ) = 1 := by
  have hd := QuasiSplitUnitary.Levi.insertBlocks_diagonal Complex.conjAe conjAe_mul_self b c (a, h)
  refine ⟨fun k => ?_, ?_⟩
  · have hk := star_mul_self_submatrix_eq_one hd (blockPos_injective' c k)
      (cutLabel_blockPos c k) (fun i hi => exists_blockPos_of_cutLabel c hi) H
    have hA : (QuasiSplitUnitary.Levi.insertBlocks Complex.conjAe conjAe_mul_self b c (a, h) :
        Matrix (Index b n) (Index b n) ℂ).submatrix (blockPos b c k) (blockPos b c k) =
        (a k : Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ) := by
      ext i j
      exact QuasiSplitUnitary.Levi.insertBlocks_left Complex.conjAe conjAe_mul_self b c _ k i j
    rw [hA] at hk
    exact hk
  · have hm := star_mul_self_submatrix_eq_one hd (middlePos_injective c)
      (cutLabel_middlePos c) (fun i hi => exists_middlePos_of_cutLabel c hi) H
    have hA : (QuasiSplitUnitary.Levi.insertBlocks Complex.conjAe conjAe_mul_self b c (a, h) :
        Matrix (Index b n) (Index b n) ℂ).submatrix (middlePos b c) (middlePos b c) =
        (h : Matrix (Index b (n - c.last)) (Index b (n - c.last)) ℂ) := by
      ext i j
      exact QuasiSplitUnitary.Levi.insertBlocks_middle Complex.conjAe conjAe_mul_self b c _ i j
    rw [hA] at hm
    exact hm

/-- The coordinates of an element of the maximal compact subgroup of a standard Levi subgroup
of the quasi-split real unitary group are unitary: the blocks satisfy `g_k* g_k = 1` and the
residual coordinate lies in the maximal compact subgroup of the residual unitary group. -/
theorem unitaryLeviEquiv_symm_mem_maximalCompact (m : (unitaryStandard b c).pair.leviSubgroup)
    (hm : m ∈ (unitaryStandard b c).pair.leviGroup.maximalCompact) :
    (∀ k, star (((unitaryLeviEquiv b c).symm m).1 k :
        Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ) *
      (((unitaryLeviEquiv b c).symm m).1 k : Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ) =
        1) ∧
    ((unitaryLeviEquiv b c).symm m).2 ∈ (unitaryReal (size b (n - c.last))).maximalCompact := by
  obtain ⟨⟨a, h⟩, rfl⟩ := (unitaryLeviEquiv b c).surjective m
  rw [ContinuousMulEquiv.symm_apply_apply]
  rw [ParabolicPair.leviGroup_maximalCompact, Subgroup.mem_subgroupOf,
    RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self] at hm
  have H := insertBlocks_star_mul_self b c a (h : GeneralLinear (size b (n - c.last)) ℂ) hm
  refine ⟨H.1, ?_⟩
  rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self]
  exact H.2

/-- **Tempered factors of unitary Levi subgroups.** Let `π` be a nonzero representation of the
standard Levi subgroup `∏_k GL_{width k}(ℂ) × U_{size b (n - c.last)}` of the quasi-split real
unitary group, tempered for a Haar measure on its zero group, and the completed tensor product
of representations `τ k` of the blocks and `σ` of the residual unitary group. Then every `τ k`
is tempered for every Haar measure on the zero group of `GL_{width k}(ℂ)`, and `σ` for every
Haar measure on the zero group of the residual group. -/
theorem unitary_isTempered_factors
    {π : HilbertRepresentation.{0, w} (unitaryStandard b c).pair.leviSubgroup}
    [Nontrivial π.Space]
    {τ : ∀ k : c.ends, HilbertRepresentation.{0, v}
      (Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ)}
    {σ : HilbertRepresentation.{0, v}
      (QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last)))}
    (hB : IsHilbertBlockModel _ _ (unitaryLeviEquiv b c) π τ σ)
    [MeasurableSpace (unitaryStandard b c).pair.leviGroup.zeroGroup]
    [BorelSpace (unitaryStandard b c).pair.leviGroup.zeroGroup]
    (μ : Measure (unitaryStandard b c).pair.leviGroup.zeroGroup) [μ.IsHaarMeasure]
    (hπ : IsTempered (unitaryStandard b c).pair.leviGroup π μ) :
    (∀ (k : c.ends) [MeasurableSpace (glComplex (c.width k)).zeroGroup]
      [BorelSpace (glComplex (c.width k)).zeroGroup]
      (ν : Measure (glComplex (c.width k)).zeroGroup),
        ν.IsHaarMeasure → IsTempered (glComplex (c.width k)) (τ k) ν) ∧
    ∀ [MeasurableSpace (unitaryReal (size b (n - c.last))).zeroGroup]
      [BorelSpace (unitaryReal (size b (n - c.last))).zeroGroup]
      (ν : Measure (unitaryReal (size b (n - c.last))).zeroGroup), ν.IsHaarMeasure →
        IsTempered (unitaryReal (size b (n - c.last))) σ ν := by
  obtain ⟨R⟩ := id hB
  have : Nontrivial (leviPullback _ _ (unitaryLeviEquiv b c) π).Space := ‹Nontrivial π.Space›
  have hyA (k : c.ends) : ∃ y ∈ kFiniteVectors (linearRepresentation (τ k).action)
      (glComplex (c.width k)).maximalCompact, y ≠ 0 := by
    have : Nontrivial (τ k).Space := R.nontrivial_factor (some k)
    exact exists_ne_zero_mem_kFiniteVectors (glComplex (c.width k)) (τ k)
  have hyH : ∃ y ∈ kFiniteVectors (linearRepresentation σ.action)
      (unitaryReal (size b (n - c.last))).maximalCompact, y ≠ 0 := by
    have : Nontrivial σ.Space := R.nontrivial_factor none
    exact exists_ne_zero_mem_kFiniteVectors (unitaryReal (size b (n - c.last))) σ
  have hK : ∀ m ∈ (unitaryStandard b c).pair.leviGroup.maximalCompact,
      (∀ k, ((unitaryLeviEquiv b c).symm m).1 k ∈ (glComplex (c.width k)).maximalCompact) ∧
      ((unitaryLeviEquiv b c).symm m).2 ∈ (unitaryReal (size b (n - c.last))).maximalCompact := by
    intro m hm
    obtain ⟨h1, h2⟩ := unitaryLeviEquiv_symm_mem_maximalCompact b c m hm
    exact ⟨fun k => ((generalLinearStructure (c.width k)).2.1.1 _).2 (h1 k), h2⟩
  refine ⟨fun k => ?_, ?_⟩
  · intro m₀ b₀ ν hν
    exact hB.isTempered_factor _ (some k) (glComplex (c.width k)) _ _ hK le_rfl hyA hyH μ hπ
      (mo := m₀) (bo := b₀) ν (hν := hν)
  · intro m₀ b₀ ν hν
    exact hB.isTempered_factor _ none (unitaryReal (size b (n - c.last))) _ _ hK le_rfl hyA hyH
      μ hπ (mo := m₀) (bo := b₀) ν (hν := hν)

/-- **Blocks of a tempered unitary Levi representation.** Let `π` be an irreducible unitary
representation of a standard Levi subgroup of the quasi-split real unitary group, tempered for
a Haar measure on its zero group, with block model `τ, σ`. Then every `τ k` and `σ` is
irreducible, unitary and tempered, and, under `TemperedGLParameterStatement`, every `τ k` has a
bounded Langlands parameter. -/
theorem unitary_blocks_of_isTempered (hGL : TemperedGLParameterStatement.{v})
    {π : HilbertRepresentation.{0, w} (unitaryStandard b c).pair.leviSubgroup}
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    {τ : ∀ k : c.ends, HilbertRepresentation.{0, v}
      (Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ)}
    {σ : HilbertRepresentation.{0, v}
      (QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last)))}
    (hB : IsHilbertBlockModel _ _ (unitaryLeviEquiv b c) π τ σ)
    [MeasurableSpace (unitaryStandard b c).pair.leviGroup.zeroGroup]
    [BorelSpace (unitaryStandard b c).pair.leviGroup.zeroGroup]
    (μ : Measure (unitaryStandard b c).pair.leviGroup.zeroGroup) [μ.IsHaarMeasure]
    (hπ : IsTempered (unitaryStandard b c).pair.leviGroup π μ) :
    (∀ k, IsIrreducibleUnitaryTempered (glComplex (c.width k)) (τ k) ∧
      ∃ ds, IsComplexHilbertParameter (τ k) ds ∧ IsBoundedComplex ds) ∧
    IsIrreducibleUnitaryTempered (unitaryReal (size b (n - c.last))) σ := by
  have : Nontrivial π.Space := hπi.1
  obtain ⟨R⟩ := id hB
  have : Nontrivial (leviPullback _ _ (unitaryLeviEquiv b c) π).Space := hπi.1
  have hpu := isUnitary_leviPullback _ _ (unitaryLeviEquiv b c) hπu
  have hpi := isIrreducible_leviPullback _ _ (unitaryLeviEquiv b c) hπi
  obtain ⟨hτ, hσ⟩ := unitary_isTempered_factors b c hB μ hπ
  refine ⟨fun k => ⟨⟨R.isUnitary_factor hpu (some k), R.isIrreducible_factor hpi (some k),
    hτ k⟩, ?_⟩, R.isUnitary_factor hpu none, R.isIrreducible_factor hpi none, hσ⟩
  let : MeasurableSpace (glComplex (c.width k)).zeroGroup := borel _
  have : BorelSpace (glComplex (c.width k)).zeroGroup := ⟨rfl⟩
  have := (glComplex (c.width k)).locallyCompactSpace_zeroGroup
  exact hGL.2 _ (τ k) (R.isUnitary_factor hpu (some k)) (R.isIrreducible_factor hpi (some k))
    Measure.haar inferInstance (hτ k Measure.haar inferInstance)

/-- **Tempered inducing data of unitary Levi subgroups.** Every irreducible unitary tempered
representation of a standard Levi subgroup of the quasi-split real unitary group is the
completed tensor product of irreducible unitary tempered representations `τ k` of the blocks
`GL_{width k}(ℂ)` and `σ` of the residual unitary group; under `TemperedGLParameterStatement`
every `τ k` has a bounded Langlands parameter. -/
theorem unitary_exists_temperedBlocks (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0, w} (unitaryStandard b c).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    [MeasurableSpace (unitaryStandard b c).pair.leviGroup.zeroGroup]
    [BorelSpace (unitaryStandard b c).pair.leviGroup.zeroGroup]
    (μ : Measure (unitaryStandard b c).pair.leviGroup.zeroGroup) [μ.IsHaarMeasure]
    (hπ : IsTempered (unitaryStandard b c).pair.leviGroup π μ) :
    ∃ (τ : ∀ k : c.ends, HilbertRepresentation.{0, w}
        (Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ))
      (σ : HilbertRepresentation.{0, w}
        (QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last)))),
      IsHilbertBlockModel _ _ (unitaryLeviEquiv b c) π τ σ ∧
      (∀ k, IsIrreducibleUnitaryTempered (glComplex (c.width k)) (τ k) ∧
        ∃ ds, IsComplexHilbertParameter (τ k) ds ∧ IsBoundedComplex ds) ∧
      IsIrreducibleUnitaryTempered (unitaryReal (size b (n - c.last))) σ := by
  obtain ⟨τ, σ, -, -, -, hB⟩ := unitary_exists_isHilbertBlockModel b c π hπu hπi
  exact ⟨τ, σ, hB, unitary_blocks_of_isTempered b c hGL hπu hπi hB μ hπ⟩

end Unitary

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
