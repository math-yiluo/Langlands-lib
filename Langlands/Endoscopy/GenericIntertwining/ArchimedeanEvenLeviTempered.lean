import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviFactors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviBlockParameters

/-! # Tempered inducing data of archimedean even orthogonal Levi subgroups

For the standard Levi subgroups `∏_k GL_{width k} × SO_{2(m - c.last) + 2}` of real
`SO(m+1, m+1)`, real `SO(m+2, m)` and complex `SO_{2m+2}` (`evenLeviEquiv`), the factors of a
block model of a tempered representation are tempered (`specialReal_isTempered_factors`,
`specialComplex_isTempered_factors`); for an irreducible unitary tempered representation the
factors are irreducible, unitary and tempered, and under `TemperedGLParameterStatement` the
blocks have bounded Langlands parameters (`specialReal_exists_temperedBlocks`,
`specialComplex_exists_temperedBlocks`). -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Archimedean MeasureTheory
open Langlands.Shimura SelfDualBlocks EvenOrthogonal.MatrixModel SplitBC
open Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

universe v w

section EvenCompact

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) {K : Type*} [RCLike K]

/-- Reindexing the residual block along `resCoord c` preserves `h* h = 1`. -/
theorem resEquiv_star_mul_self (h : GeneralLinear (size .sp (m - c.last + 1)) K)
    (H : star (resEquiv c K h : Matrix (Index .sp (m + 1 - c.widen.last))
        (Index .sp (m + 1 - c.widen.last)) K) *
      (resEquiv c K h : Matrix (Index .sp (m + 1 - c.widen.last))
        (Index .sp (m + 1 - c.widen.last)) K) = 1) :
    star (h : Matrix (Coord (m - c.last)) (Coord (m - c.last)) K) *
      (h : Matrix (Coord (m - c.last)) (Coord (m - c.last)) K) = 1 := by
  refine (Matrix.reindexAlgEquiv K K (resCoord c)).injective ?_
  rw [map_mul, map_one]
  exact H

variable (split : Bool) [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hreal : split = false → ∀ a : K, star a = a)
  [IsModuleTopology ℝ (evenMat (m - c.last) K)]
  (hp' : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat (m - c.last) K)).IsPositive)

/-- The coordinates of an element of the maximal compact subgroup of a standard Levi subgroup
of `SO_{2m+2}` are unitary: the blocks satisfy `g_k* g_k = 1` and the residual coordinate lies
in the maximal compact subgroup of the residual group. -/
theorem evenLeviEquiv_symm_mem_maximalCompact
    (g : (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.leviSubgroup)
    (hg : g ∈
      (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair.leviGroup.maximalCompact) :
    (∀ k, star (((evenLeviEquiv c split hp hreal).symm g).1 k :
        Matrix (Fin (c.widen.width k)) (Fin (c.widen.width k)) K) *
      (((evenLeviEquiv c split hp hreal).symm g).1 k :
        Matrix (Fin (c.widen.width k)) (Fin (c.widen.width k)) K) = 1) ∧
    ((evenLeviEquiv c split hp hreal).symm g).2 ∈
      (specialGroup _ (evenModel (m - c.last) split K hp') rfl).maximalCompact := by
  obtain ⟨p, rfl⟩ := (evenLeviEquiv c split hp hreal).surjective g
  rw [ContinuousMulEquiv.symm_apply_apply]
  rw [ParabolicPair.leviGroup_maximalCompact, Subgroup.mem_subgroupOf,
    RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self] at hg
  have H := leviHom_star_mul_self .sp c.widen p.1 (resEquiv c K p.2) hg
  refine ⟨H.1, ?_⟩
  rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self]
  exact resEquiv_star_mul_self c _ H.2

end EvenCompact

section EvenLevis

/-- The Levi group, as a real reductive group, of the standard flag with the labels
`cutLabel .sp c.widen` of real `SO(m+1, m+1)` (`split = true`) or `SO(m+2, m)`
(`split = false`). -/
abbrev specialRealLevi (m : ℕ) (split : Bool) (c : EvenOrthogonal.Cuts m) :=
  (specialFlag m split ℝ (isPositive_ofStar_realMatrix _) (cutLabel .sp c.widen)
    (evenPerm_widen m split c)).pair.leviGroup

/-- The Levi group, as a real reductive group, of the standard flag with the labels
`cutLabel .sp c.widen` of complex `SO_{2m+2}`. -/
abbrev specialComplexLevi (m : ℕ) (c : EvenOrthogonal.Cuts m) :=
  (specialFlag m true ℂ (isPositive_ofStar_complexMatrix _) (cutLabel .sp c.widen)
    (evenPerm_widen m true c)).pair.leviGroup

end EvenLevis

section EvenModels

variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

/-- **Tempered factors of real even orthogonal Levi subgroups.** Let `π` be a nonzero
representation of the standard Levi subgroup `∏_k GL_{width k}(ℝ) × SO_{2(m - c.last) + 2}` of
real `SO(m+1, m+1)` or `SO(m+2, m)`, tempered for a Haar measure on its zero group, and the
completed tensor product of representations `τ k` of the blocks and `σ` of the residual group.
Then every `τ k` is tempered for every Haar measure on `{g | |det g| = 1}`, and `σ` is tempered
for every Haar measure on the zero group of the residual group. -/
theorem specialReal_isTempered_factors (split : Bool)
    {π : HilbertRepresentation.{0, w}
      (specialFlag m split ℝ (isPositive_ofStar_realMatrix _) (cutLabel .sp c.widen)
        (evenPerm_widen m split c)).pair.leviSubgroup}
    [Nontrivial π.Space]
    {τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, v}
      (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℝ)}
    {σ : HilbertRepresentation.{0, v} (evenSO (m - c.last) split ℝ)}
    (hB : IsHilbertBlockModel _ _ (evenLeviEquiv c split (isPositive_ofStar_realMatrix _)
      (fun _ a => star_trivial a)) π τ σ)
    [MeasurableSpace (specialRealLevi m split c).zeroGroup]
    [BorelSpace (specialRealLevi m split c).zeroGroup]
    (μ : Measure (specialRealLevi m split c).zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (specialRealLevi m split c) π μ) :
    (∀ (k : c.widen.ends) [MeasurableSpace (glReal (c.widen.width k)).zeroGroup]
      [BorelSpace (glReal (c.widen.width k)).zeroGroup]
      (ν : Measure (glReal (c.widen.width k)).zeroGroup),
        ν.IsHaarMeasure → IsTempered (glReal (c.widen.width k)) (τ k) ν) ∧
    ∀ [MeasurableSpace (specialReal (m - c.last) split).zeroGroup]
      [BorelSpace (specialReal (m - c.last) split).zeroGroup]
      (ν : Measure (specialReal (m - c.last) split).zeroGroup), ν.IsHaarMeasure →
        IsTempered (specialReal (m - c.last) split) σ ν := by
  obtain ⟨R⟩ := id hB
  have : Nontrivial (leviPullback _ _ (evenLeviEquiv c split (isPositive_ofStar_realMatrix _)
    (fun _ a => star_trivial a)) π).Space := ‹Nontrivial π.Space›
  have hyA (k : c.widen.ends) : ∃ y ∈ kFiniteVectors (linearRepresentation (τ k).action)
      (glReal (c.widen.width k)).maximalCompact, y ≠ 0 := by
    have : Nontrivial (τ k).Space := R.nontrivial_factor (some k)
    exact exists_ne_zero_mem_kFiniteVectors (glReal (c.widen.width k)) (τ k)
  have hyH : ∃ y ∈ kFiniteVectors (linearRepresentation σ.action)
      (specialReal (m - c.last) split).maximalCompact, y ≠ 0 := by
    have : Nontrivial σ.Space := R.nontrivial_factor none
    exact exists_ne_zero_mem_kFiniteVectors (specialReal (m - c.last) split) σ
  have hK : ∀ g ∈ (specialRealLevi m split c).maximalCompact,
      (∀ k, ((evenLeviEquiv c split (isPositive_ofStar_realMatrix _)
        (fun _ a => star_trivial a)).symm g).1 k ∈ (glReal (c.widen.width k)).maximalCompact) ∧
      ((evenLeviEquiv c split (isPositive_ofStar_realMatrix _)
        (fun _ a => star_trivial a)).symm g).2 ∈ (specialReal (m - c.last) split).maximalCompact := by
    intro g hg
    obtain ⟨h1, h2⟩ := evenLeviEquiv_symm_mem_maximalCompact c split
      (isPositive_ofStar_realMatrix _) (fun _ a => star_trivial a)
      (isPositive_ofStar_realMatrix _) g hg
    refine ⟨fun k => ((generalLinearStructure (c.widen.width k)).1.1 _).2 ?_, h2⟩
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h1 k
  refine ⟨fun k => ?_, ?_⟩
  · intro m₀ b₀ ν hν
    exact hB.isTempered_factor _ (some k) (glReal (c.widen.width k)) _ _ hK le_rfl hyA hyH μ hπ
      (mo := m₀) (bo := b₀) ν (hν := hν)
  · intro m₀ b₀ ν hν
    exact hB.isTempered_factor _ none (specialReal (m - c.last) split) _ _ hK le_rfl hyA hyH μ hπ
      (mo := m₀) (bo := b₀) ν (hν := hν)

/-- **Tempered factors of complex even orthogonal Levi subgroups.** The complex counterpart of
`specialReal_isTempered_factors`: the blocks `τ k` of `GL_{width k}(ℂ)` are tempered for every
Haar measure on `{g | |det g| = 1}`, and `σ` for every Haar measure on the zero group of the
residual group. -/
theorem specialComplex_isTempered_factors
    {π : HilbertRepresentation.{0, w}
      (specialFlag m true ℂ (isPositive_ofStar_complexMatrix _) (cutLabel .sp c.widen)
        (evenPerm_widen m true c)).pair.leviSubgroup}
    [Nontrivial π.Space]
    {τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, v}
      (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℂ)}
    {σ : HilbertRepresentation.{0, v} (evenSO (m - c.last) true ℂ)}
    (hB : IsHilbertBlockModel _ _ (evenLeviEquiv c true (isPositive_ofStar_complexMatrix _)
      (fun h => absurd h (by decide))) π τ σ)
    [MeasurableSpace (specialComplexLevi m c).zeroGroup]
    [BorelSpace (specialComplexLevi m c).zeroGroup]
    (μ : Measure (specialComplexLevi m c).zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (specialComplexLevi m c) π μ) :
    (∀ (k : c.widen.ends) [MeasurableSpace (glComplex (c.widen.width k)).zeroGroup]
      [BorelSpace (glComplex (c.widen.width k)).zeroGroup]
      (ν : Measure (glComplex (c.widen.width k)).zeroGroup),
        ν.IsHaarMeasure → IsTempered (glComplex (c.widen.width k)) (τ k) ν) ∧
    ∀ [MeasurableSpace (specialComplex (m - c.last)).zeroGroup]
      [BorelSpace (specialComplex (m - c.last)).zeroGroup]
      (ν : Measure (specialComplex (m - c.last)).zeroGroup), ν.IsHaarMeasure →
        IsTempered (specialComplex (m - c.last)) σ ν := by
  obtain ⟨R⟩ := id hB
  have : Nontrivial (leviPullback _ _ (evenLeviEquiv c true (isPositive_ofStar_complexMatrix _)
    (fun h => absurd h (by decide))) π).Space := ‹Nontrivial π.Space›
  have hyA (k : c.widen.ends) : ∃ y ∈ kFiniteVectors (linearRepresentation (τ k).action)
      (glComplex (c.widen.width k)).maximalCompact, y ≠ 0 := by
    have : Nontrivial (τ k).Space := R.nontrivial_factor (some k)
    exact exists_ne_zero_mem_kFiniteVectors (glComplex (c.widen.width k)) (τ k)
  have hyH : ∃ y ∈ kFiniteVectors (linearRepresentation σ.action)
      (specialComplex (m - c.last)).maximalCompact, y ≠ 0 := by
    have : Nontrivial σ.Space := R.nontrivial_factor none
    exact exists_ne_zero_mem_kFiniteVectors (specialComplex (m - c.last)) σ
  have hK : ∀ g ∈ (specialComplexLevi m c).maximalCompact,
      (∀ k, ((evenLeviEquiv c true (isPositive_ofStar_complexMatrix _)
        (fun h => absurd h (by decide))).symm g).1 k ∈
          (glComplex (c.widen.width k)).maximalCompact) ∧
      ((evenLeviEquiv c true (isPositive_ofStar_complexMatrix _)
        (fun h => absurd h (by decide))).symm g).2 ∈ (specialComplex (m - c.last)).maximalCompact := by
    intro g hg
    obtain ⟨h1, h2⟩ := evenLeviEquiv_symm_mem_maximalCompact c true
      (isPositive_ofStar_complexMatrix _) (fun h => absurd h (by decide))
      (isPositive_ofStar_complexMatrix _) g hg
    exact ⟨fun k => ((generalLinearStructure (c.widen.width k)).2.1.1 _).2 (h1 k), h2⟩
  refine ⟨fun k => ?_, ?_⟩
  · intro m₀ b₀ ν hν
    exact hB.isTempered_factor _ (some k) (glComplex (c.widen.width k)) _ _ hK le_rfl hyA hyH μ
      hπ (mo := m₀) (bo := b₀) ν (hν := hν)
  · intro m₀ b₀ ν hν
    exact hB.isTempered_factor _ none (specialComplex (m - c.last)) _ _ hK le_rfl hyA hyH μ hπ
      (mo := m₀) (bo := b₀) ν (hν := hν)

/-- **Blocks of a tempered real even orthogonal Levi representation.** Let `π` be an
irreducible unitary representation of the standard Levi subgroup
`∏_k GL_{width k}(ℝ) × SO_{2(m - c.last) + 2}` of real `SO(m+1, m+1)` or `SO(m+2, m)`, tempered
for a Haar measure on its zero group, with block model `τ, σ`. Then every `τ k` and `σ` is
irreducible, unitary and tempered, and, under `TemperedGLParameterStatement`, every `τ k` has a
bounded Langlands parameter. -/
theorem specialReal_blocks_of_isTempered (split : Bool) (hGL : TemperedGLParameterStatement.{v})
    {π : HilbertRepresentation.{0, w}
      (specialFlag m split ℝ (isPositive_ofStar_realMatrix _) (cutLabel .sp c.widen)
        (evenPerm_widen m split c)).pair.leviSubgroup}
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    {τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, v}
      (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℝ)}
    {σ : HilbertRepresentation.{0, v} (evenSO (m - c.last) split ℝ)}
    (hB : IsHilbertBlockModel _ _ (evenLeviEquiv c split (isPositive_ofStar_realMatrix _)
      (fun _ a => star_trivial a)) π τ σ)
    [MeasurableSpace (specialRealLevi m split c).zeroGroup]
    [BorelSpace (specialRealLevi m split c).zeroGroup]
    (μ : Measure (specialRealLevi m split c).zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (specialRealLevi m split c) π μ) :
    (∀ k, IsIrreducibleUnitaryTempered (glReal (c.widen.width k)) (τ k) ∧
      ∃ ds, IsRealHilbertParameter (τ k) ds ∧ IsBoundedReal ds) ∧
    IsIrreducibleUnitaryTempered (specialReal (m - c.last) split) σ := by
  have : Nontrivial π.Space := hπi.1
  obtain ⟨R⟩ := id hB
  have : Nontrivial (leviPullback _ _ (evenLeviEquiv c split (isPositive_ofStar_realMatrix _)
    (fun _ a => star_trivial a)) π).Space := hπi.1
  have hpu := isUnitary_leviPullback _ _ (evenLeviEquiv c split (isPositive_ofStar_realMatrix _)
    (fun _ a => star_trivial a)) hπu
  have hpi := isIrreducible_leviPullback _ _
    (evenLeviEquiv c split (isPositive_ofStar_realMatrix _) (fun _ a => star_trivial a)) hπi
  obtain ⟨hτ, hσ⟩ := specialReal_isTempered_factors c split hB μ hπ
  refine ⟨fun k => ⟨⟨R.isUnitary_factor hpu (some k), R.isIrreducible_factor hpi (some k),
    hτ k⟩, ?_⟩, R.isUnitary_factor hpu none, R.isIrreducible_factor hpi none, hσ⟩
  let : MeasurableSpace (glReal (c.widen.width k)).zeroGroup := borel _
  have : BorelSpace (glReal (c.widen.width k)).zeroGroup := ⟨rfl⟩
  have := (glReal (c.widen.width k)).locallyCompactSpace_zeroGroup
  exact hGL.1 _ (τ k) (R.isUnitary_factor hpu (some k)) (R.isIrreducible_factor hpi (some k))
    Measure.haar inferInstance (hτ k Measure.haar inferInstance)

/-- **Blocks of a tempered complex even orthogonal Levi representation.** The complex
counterpart of `specialReal_blocks_of_isTempered`, for the blocks `GL_{width k}(ℂ)` and the
residual group of complex `SO_{2m+2}`. -/
theorem specialComplex_blocks_of_isTempered (hGL : TemperedGLParameterStatement.{v})
    {π : HilbertRepresentation.{0, w}
      (specialFlag m true ℂ (isPositive_ofStar_complexMatrix _) (cutLabel .sp c.widen)
        (evenPerm_widen m true c)).pair.leviSubgroup}
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    {τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, v}
      (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℂ)}
    {σ : HilbertRepresentation.{0, v} (evenSO (m - c.last) true ℂ)}
    (hB : IsHilbertBlockModel _ _ (evenLeviEquiv c true (isPositive_ofStar_complexMatrix _)
      (fun h => absurd h (by decide))) π τ σ)
    [MeasurableSpace (specialComplexLevi m c).zeroGroup]
    [BorelSpace (specialComplexLevi m c).zeroGroup]
    (μ : Measure (specialComplexLevi m c).zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (specialComplexLevi m c) π μ) :
    (∀ k, IsIrreducibleUnitaryTempered (glComplex (c.widen.width k)) (τ k) ∧
      ∃ ds, IsComplexHilbertParameter (τ k) ds ∧ IsBoundedComplex ds) ∧
    IsIrreducibleUnitaryTempered (specialComplex (m - c.last)) σ := by
  have : Nontrivial π.Space := hπi.1
  obtain ⟨R⟩ := id hB
  have : Nontrivial (leviPullback _ _ (evenLeviEquiv c true (isPositive_ofStar_complexMatrix _)
    (fun h => absurd h (by decide))) π).Space := hπi.1
  have hpu := isUnitary_leviPullback _ _ (evenLeviEquiv c true
    (isPositive_ofStar_complexMatrix _) (fun h => absurd h (by decide))) hπu
  have hpi := isIrreducible_leviPullback _ _ (evenLeviEquiv c true
    (isPositive_ofStar_complexMatrix _) (fun h => absurd h (by decide))) hπi
  obtain ⟨hτ, hσ⟩ := specialComplex_isTempered_factors c hB μ hπ
  refine ⟨fun k => ⟨⟨R.isUnitary_factor hpu (some k), R.isIrreducible_factor hpi (some k),
    hτ k⟩, ?_⟩, R.isUnitary_factor hpu none, R.isIrreducible_factor hpi none, hσ⟩
  let : MeasurableSpace (glComplex (c.widen.width k)).zeroGroup := borel _
  have : BorelSpace (glComplex (c.widen.width k)).zeroGroup := ⟨rfl⟩
  have := (glComplex (c.widen.width k)).locallyCompactSpace_zeroGroup
  exact hGL.2 _ (τ k) (R.isUnitary_factor hpu (some k)) (R.isIrreducible_factor hpi (some k))
    Measure.haar inferInstance (hτ k Measure.haar inferInstance)

/-- **Tempered inducing data of real even orthogonal Levi subgroups.** Every irreducible unitary
tempered representation of a standard Levi subgroup of real `SO(m+1, m+1)` or `SO(m+2, m)` is
the completed tensor product of irreducible unitary tempered representations `τ k` of the
blocks `GL_{width k}(ℝ)` and `σ` of the residual group; under `TemperedGLParameterStatement`
every `τ k` has a bounded Langlands parameter. -/
theorem specialReal_exists_temperedBlocks (split : Bool) (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0, w}
      (specialFlag m split ℝ (isPositive_ofStar_realMatrix _) (cutLabel .sp c.widen)
        (evenPerm_widen m split c)).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    [MeasurableSpace (specialRealLevi m split c).zeroGroup]
    [BorelSpace (specialRealLevi m split c).zeroGroup]
    (μ : Measure (specialRealLevi m split c).zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (specialRealLevi m split c) π μ) :
    ∃ (τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, w}
        (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℝ))
      (σ : HilbertRepresentation.{0, w} (evenSO (m - c.last) split ℝ)),
      IsHilbertBlockModel _ _ (evenLeviEquiv c split (isPositive_ofStar_realMatrix _)
        (fun _ a => star_trivial a)) π τ σ ∧
      (∀ k, IsIrreducibleUnitaryTempered (glReal (c.widen.width k)) (τ k) ∧
        ∃ ds, IsRealHilbertParameter (τ k) ds ∧ IsBoundedReal ds) ∧
      IsIrreducibleUnitaryTempered (specialReal (m - c.last) split) σ := by
  obtain ⟨τ, σ, _, _, _, hB⟩ := specialReal_exists_isHilbertBlockModel c split π hπu hπi
  exact ⟨τ, σ, hB, specialReal_blocks_of_isTempered c split hGL hπu hπi hB μ hπ⟩

/-- **Tempered inducing data of complex even orthogonal Levi subgroups.** The complex
counterpart of `specialReal_exists_temperedBlocks`. -/
theorem specialComplex_exists_temperedBlocks (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0, w}
      (specialFlag m true ℂ (isPositive_ofStar_complexMatrix _) (cutLabel .sp c.widen)
        (evenPerm_widen m true c)).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    [MeasurableSpace (specialComplexLevi m c).zeroGroup]
    [BorelSpace (specialComplexLevi m c).zeroGroup]
    (μ : Measure (specialComplexLevi m c).zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (specialComplexLevi m c) π μ) :
    ∃ (τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, w}
        (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℂ))
      (σ : HilbertRepresentation.{0, w} (evenSO (m - c.last) true ℂ)),
      IsHilbertBlockModel _ _ (evenLeviEquiv c true (isPositive_ofStar_complexMatrix _)
        (fun h => absurd h (by decide))) π τ σ ∧
      (∀ k, IsIrreducibleUnitaryTempered (glComplex (c.widen.width k)) (τ k) ∧
        ∃ ds, IsComplexHilbertParameter (τ k) ds ∧ IsBoundedComplex ds) ∧
      IsIrreducibleUnitaryTempered (specialComplex (m - c.last)) σ := by
  obtain ⟨τ, σ, _, _, _, hB⟩ := specialComplex_exists_isHilbertBlockModel c π hπu hπi
  exact ⟨τ, σ, hB, specialComplex_blocks_of_isTempered c hGL hπu hπi hB μ hπ⟩

end EvenModels

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
