import Langlands.Endoscopy.TwistedGL.MiddleRectangleStatement
import Langlands.Endoscopy.TwistedGL.MiddleRectangleUpper
import Langlands.Endoscopy.TwistedGL.RowComparisonProof
import Langlands.Endoscopy.TwistedGL.ReorderingNonzeroProof
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.UnitaryIsomorphismProof
import Langlands.Representation.NormalizedIntertwining.CocycleProof
import Langlands.Representation.NormalizedIntertwining.RestrictedCocycle
import Langlands.Representation.NormalizedIntertwining.AffineRestriction
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableHolomorphy
import Langlands.Representation.NormalizedIntertwining.RefinementCompactChart
import Langlands.Representation.NormalizedIntertwining.SegmentRunMergeFactor
import Langlands.Representation.NormalizedIntertwining.PermutedDataTransport
import Langlands.Representation.NormalizedIntertwining.CocyclePrinciple
import Langlands.Representation.NormalizedIntertwining.SegmentInducedMaps
import Langlands.Representation.CuspidalSupport.CuspidalEmbeddingProof

/-! # The middle rectangle of the GL standard-module comparison -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining
  Classification

universe u v

section Transport

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

/-- Restricted presentations of normalized operators transport along equalities of
the shape, the blocks, the permutation and the parameter map, with the same
denominator and numerators that agree up to the identification of the spaces. -/
theorem exists_restrictedPresentation_transport {N : ℕ} {B₁ B₂ : BlockShape N}
    (h : B₁ = B₂) {π₁ : Blocks.{u, max u v} F.canonicalTopologicalData B₁}
    {π₂ : Blocks.{u, max u v} F.canonicalTopologicalData B₂} (hπ : HEq π₁ π₂)
    {σ₁ : Equiv.Perm (Fin B₁.length)} {σ₂ : Equiv.Perm (Fin B₂.length)} (hσ : HEq σ₁ σ₂)
    {κ : Type} [Fintype κ] {θ₁ : (κ → ℂ) → Fin B₁.length → ℂ}
    {θ₂ : (κ → ℂ) → Fin B₂.length → ℂ} (hθ : HEq θ₁ θ₂)
    (P₁ : RationalFamily π₁ (permutedBlocks σ₁ π₁) θ₁ (fun t => permutedParameter σ₁ (θ₁ t)))
    (hP₁ : IsRestrictedPresentation (IsNormalizedPresentation.{u, v} F ψ ν σ₁ π₁) θ₁ P₁) :
    ∃ P₂ : RationalFamily π₂ (permutedBlocks σ₂ π₂) θ₂ (fun t => permutedParameter σ₂ (θ₂ t)),
      IsRestrictedPresentation (IsNormalizedPresentation.{u, v} F ψ ν σ₂ π₂) θ₂ P₂ ∧
      P₂.den = P₁.den ∧
      ∀ t (x₁ : induced F.canonicalTopologicalData B₁ π₁ (θ₁ t))
        (x₂ : induced F.canonicalTopologicalData B₂ π₂ (θ₂ t)),
        HEq x₁ x₂ → HEq (P₂.num t x₂) (P₁.num t x₁) := by
  subst h
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hθ
  refine ⟨P₁, hP₁, rfl, fun t x₁ x₂ hx => ?_⟩
  obtain rfl := eq_of_heq hx
  rfl

/-- Values of normalized operators agree along equalities of the shape, the blocks, the
permutation and the parameter. -/
theorem normalizedValue_heq {N : ℕ} {B₁ B₂ : BlockShape N}
    (h : B₁ = B₂) {π₁ : Blocks.{u, max u v} F.canonicalTopologicalData B₁}
    {π₂ : Blocks.{u, max u v} F.canonicalTopologicalData B₂} (hπ : HEq π₁ π₂)
    {σ₁ : Equiv.Perm (Fin B₁.length)} {σ₂ : Equiv.Perm (Fin B₂.length)} (hσ : HEq σ₁ σ₂)
    {s₁ : Fin B₁.length → ℂ} {s₂ : Fin B₂.length → ℂ} (hs : HEq s₁ s₂)
    {V₁ : InducedMap F.canonicalTopologicalData B₁ π₁ s₁ (permutedBlocks σ₁ π₁)
      (permutedParameter σ₁ s₁)}
    {V₂ : InducedMap F.canonicalTopologicalData B₂ π₂ s₂ (permutedBlocks σ₂ π₂)
      (permutedParameter σ₂ s₂)}
    (hV₁ : IsNormalizedValue.{u, v} F ψ ν σ₁ π₁ s₁ V₁)
    (hV₂ : IsNormalizedValue.{u, v} F ψ ν σ₂ π₂ s₂ V₂)
    {x₁ : induced F.canonicalTopologicalData B₁ π₁ s₁}
    {x₂ : induced F.canonicalTopologicalData B₂ π₂ s₂} (hx : HEq x₁ x₂) :
    HEq (V₁ x₁) (V₂ x₂) := by
  subst h
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hx
  rw [hV₁.unique hV₂]

end Transport

section PermutationIdentities

theorem perm_sort_mul_apply {α : Type*} (τ r : Equiv.Perm α) (i : α) :
    r⁻¹⁻¹ ((τ * r)⁻¹ i) = τ⁻¹ i := by
  rw [inv_inv, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def r, Equiv.apply_symm_apply]

end PermutationIdentities

section Parts

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

local notation "𝕋" => F.canonicalTopologicalData

/-- For tempered blocks and a weakly decreasing parameter, every normalized operator is
holomorphic with nonzero value (MW §I.1 (2)). -/
theorem normalizedHolomorphic_of_antitone {N : ℕ} {D : BlockShape N}
    (π : Blocks.{u, max u v} 𝕋 D)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation)
    (s : Fin D.length → ℂ) (hs : Antitone (fun i => (s i).re)) (σ : Equiv.Perm (Fin D.length)) :
    IsNormalizedHolomorphicAt.{u, v} F ψ ν σ π s ∧
      ∀ A, IsNormalizedValue.{u, v} F ψ ν σ π s A → A ≠ 0 :=
  temperedHolomorphy.{u, v} p F ψ ν N D π hπ σ s (by
    intro ij hij
    rw [Complex.sub_re, sub_nonneg]
    exact hs ((mem_permutationInversions_iff _ _ _).mp hij).1.le)

variable {N : ℕ} (D : BlockShape N) (π : Blocks.{u, max u v} F.canonicalTopologicalData D)
  (s : Fin D.length → ℂ)
  (τ r r' : Equiv.Perm (Fin D.length))

/-- The quotient map: existence, uniqueness and bijectivity of the normalized value at
zero for irreducible admissible unitarizable blocks (MW §I.1 (3)). -/
theorem quotientValue_existsUnique {B : BlockShape N} (J : Blocks.{u, max u v} 𝕋 B)
    (hJ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (J i).representation ∧ (J i).IsAdmissible ∧
        IsUnitarizable (J i).representation)
    (σ : Equiv.Perm (Fin B.length)) :
    (∃! R, IsNormalizedValue.{u, v} F ψ ν σ J 0 R) ∧
      ∀ R, IsNormalizedValue.{u, v} F ψ ν σ J 0 R → Function.Bijective R := by
  have h := unitaryIsomorphism.{u, v} p F ψ ν N B J hJ σ 0 (fun ij _ => by simp)
  obtain ⟨R, hR⟩ := h.1.exists_value
  exact ⟨⟨R, hR, fun R' hR' => hR'.unique hR⟩, h.2⟩

end Parts

section ChartEntire

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData} {N : ℕ}
  {κ : Type} [Fintype κ]

/-- A family of maps `I(π, θ t) → I(π', θ' t)` that acts on compact restrictions through
linear maps of the compact charts whose values on every fixed chart vector form an entire
family of the parameter. -/
def IsChartEntire {B B' : BlockShape N} {π : Blocks.{u, v} T B} {π' : Blocks.{u, v} T B'}
    {θ : (κ → ℂ) → Fin B.length → ℂ} {θ' : (κ → ℂ) → Fin B'.length → ℂ}
    (α : ∀ t, induced T B π (θ t) → induced T B' π' (θ' t)) : Prop :=
  ∃ C : (κ → ℂ) → CompactChart T B π →ₗ[ℂ] CompactChart T B' π',
    (∀ t f, compactRestriction (α t f) = C t (compactRestriction f)) ∧
      ∀ φ, IsEntireFamily (fun t => C t φ)

variable {B B' B'' : BlockShape N} {π : Blocks.{u, v} T B} {π' : Blocks.{u, v} T B'}
  {π'' : Blocks.{u, v} T B''} {θ : (κ → ℂ) → Fin B.length → ℂ}
  {θ' : (κ → ℂ) → Fin B'.length → ℂ} {θ'' : (κ → ℂ) → Fin B''.length → ℂ}

theorem IsChartEntire.comp {α : ∀ t, induced T B π (θ t) → induced T B' π' (θ' t)}
    {β : ∀ t, induced T B' π' (θ' t) → induced T B'' π'' (θ'' t)}
    (hα : IsChartEntire α) (hβ : IsChartEntire β) :
    IsChartEntire (fun t f => β t (α t f)) := by
  obtain ⟨Cα, hα, hEα⟩ := hα
  obtain ⟨Cβ, hβ, hEβ⟩ := hβ
  refine ⟨fun t => (Cβ t).comp (Cα t), fun t f => by rw [hβ, hα]; rfl, fun φ => ?_⟩
  obtain ⟨n, c, w, hc, h⟩ := hEα φ
  have heq : (fun t => (Cβ t).comp (Cα t) φ) =
      fun t => ∑ l ∈ Finset.univ, c l t • Cβ t (w l) := by
    funext t
    have ht : Cα t φ = ∑ l, c l t • w l := h t
    rw [LinearMap.comp_apply, ht, map_sum]
    simp only [map_smul]
  rw [heq]
  exact IsEntireFamily.sum _ fun l _ => (hEβ (w l)).smul (hc l)

theorem IsChartEntire.smul {α : ∀ t, induced T B π (θ t) → induced T B' π' (θ' t)}
    (hα : IsChartEntire α) {a : (κ → ℂ) → ℂ} (ha : IsEntire a) :
    IsChartEntire (fun t f => a t • α t f) := by
  obtain ⟨C, hC, hE⟩ := hα
  exact ⟨fun t => a t • C t, fun t f => by rw [map_smul, hC]; rfl,
    fun φ => (hE φ).smul ha⟩

theorem isChartEntire_of_fixed {α : ∀ t, induced T B π (θ t) → induced T B' π' (θ' t)}
    (L : CompactChart T B π →ₗ[ℂ] CompactChart T B' π')
    (hL : ∀ t f, compactRestriction (α t f) = L (compactRestriction f)) :
    IsChartEntire α :=
  ⟨fun _ => L, hL, fun φ => IsEntireFamily.const (L φ)⟩

theorem isChartEntire_num (P : RationalFamily π π' θ θ') :
    IsChartEntire (fun t f => P.num t f) :=
  ⟨fun t => P.chartNumerator (parameterPoint T t), P.chart,
    fun φ => P.isEntireFamily_chartNumerator φ⟩

/-- Two chart-entire families that agree after multiplication by an entire function that
does not vanish identically agree everywhere. -/
theorem IsChartEntire.eq_of_smul_eq {α β : ∀ t, induced T B π (θ t) → induced T B' π' (θ' t)}
    (hα : IsChartEntire α) (hβ : IsChartEntire β) {d : (κ → ℂ) → ℂ} (hd : IsEntire d)
    (hne : ∃ t, d t ≠ 0) (he : ∀ t f, d t • α t f = d t • β t f) (t : κ → ℂ)
    (f : induced T B π (θ t)) : α t f = β t f := by
  obtain ⟨Cα, hCα, hEα⟩ := hα
  obtain ⟨Cβ, hCβ, hEβ⟩ := hβ
  apply compactRestriction_injective (θ' t)
  rw [hCα, hCβ]
  have hz := ((hEα (compactRestriction f)).sub (hEβ (compactRestriction f))).eq_zero_of_eqOn_open
    hd.isOpen_ne_zero hne (fun t' ht' => by
      let f' := extendParameterEquiv π (θ t) (θ t') f
      have hf' : compactRestriction f' = compactRestriction f :=
        compactRestriction_extendParameterEquiv _ _ f
      have h' : α t' f' = β t' f' := smul_right_injective _ ht' (he t' f')
      change Cα t' (compactRestriction f) - Cβ t' (compactRestriction f) = 0
      rw [← hf', ← hCα, ← hCβ, h', sub_self]) t
  exact sub_eq_zero.mp hz

/-- The product of two entire functions that do not vanish identically does not vanish
identically. -/
theorem exists_mul_ne_zero_of_isEntire {a b : (κ → ℂ) → ℂ} (ha : IsEntire a) (hb : IsEntire b)
    (ha' : ∃ t, a t ≠ 0) (hb' : ∃ t, b t ≠ 0) : ∃ t, a t * b t ≠ 0 := by
  have hd := (ha.dense_ne_zero ha').inter_of_isOpen_left (hb.dense_ne_zero hb') ha.isOpen_ne_zero
  obtain ⟨t, h₁, h₂⟩ := hd.nonempty
  exact ⟨t, mul_ne_zero h₁ h₂⟩

/-- Identifications of induced spaces along equal data act on compact charts by one fixed
linear map. -/
theorem isChartEntire_inducedCast {B B' : BlockShape N} (h : B = B')
    {π : Blocks.{u, v} T B} {π' : Blocks.{u, v} T B'} (hπ : HEq π π')
    {θ : (κ → ℂ) → Fin B.length → ℂ} {θ' : (κ → ℂ) → Fin B'.length → ℂ}
    (hθ : ∀ t, HEq (θ t) (θ' t)) :
    IsChartEntire (θ := θ) (θ' := θ') (fun t f => inducedCast T h hπ (hθ t) f) :=
  isChartEntire_of_fixed _ (fun t f => compactRestriction_inducedCast (T := T) h hπ (hθ t) f)

end ChartEntire

section RowCharts

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ} (B : BlockShape n)
  (S : BlockRefinement B) (δ : ∀ i, Blocks.{u, max u v} F.canonicalTopologicalData (S i))
  (v : ∀ i, Fin (S i).length → ℝ) (J : Blocks.{u, max u v} F.canonicalTopologicalData B)
  (q : RowMaps.{u, v} F B S δ v J)

set_option maxHeartbeats 1600000 in
/-- The induced row maps act on compact charts by one linear map at all outer parameters. -/
theorem isChartEntire_fromRows :
    IsChartEntire (κ := Fin B.length) (θ := refinedParameter B S v) (θ' := fun t => t)
      (fun t f => fromRows.{u, v} F B S δ v J q t f) := by
  let := F.canonicalTopologicalData.topology
  let T := F.canonicalTopologicalData
  let Y := refinedBlocks T B S δ v
  let e : ∀ i, Y i ≅ T.twistedProductInduced (S i) (δ i) (v i) := fun _ => Iso.refl _
  let E := fun t : Fin B.length → ℂ => refinementSourceEquiv T B S Y δ v t e
  have hinv := inverseCompactChart_apply (T := T) (0 : Fin B.length → ℂ) E
    (mapCompactChart (refinementCoefficientEval T B S Y δ v e))
    (compactRestriction_refinementSourceEquiv T B S Y δ v e)
  refine isChartEntire_of_fixed ((compactBlockMap q).comp (inverseCompactChart 0 E))
    (fun t f => ?_)
  rw [LinearMap.comp_apply, hinv t f]
  rfl

set_option maxHeartbeats 1600000 in
/-- The permuted row maps act on compact charts by one linear map at all outer
parameters. -/
theorem isChartEntire_fromPermutedRows (σ : Equiv.Perm (Fin B.length)) :
    IsChartEntire (κ := Fin B.length)
      (θ := fun t => permutedParameter (refinedPermutation B S σ) (refinedParameter B S v t))
      (θ' := fun t => permutedParameter σ t)
      (fun t f => fromPermutedRows.{u, v} F B S δ v J q σ t f) := by
  let := F.canonicalTopologicalData.topology
  let T := F.canonicalTopologicalData
  let Y := refinedBlocks T B S δ v
  let e : ∀ i, Y i ≅ T.twistedProductInduced (S i) (δ i) (v i) := fun _ => Iso.refl _
  let E := fun t : Fin B.length → ℂ => refinementTargetEquiv T B S σ Y δ v t e
  have hinv := inverseCompactChart_apply (T := T) (0 : Fin B.length → ℂ) E
    (mapCompactChart (refinementTargetCoefficientEval T B S σ Y δ v e))
    (compactRestriction_refinementTargetEquiv T B S σ Y δ v e)
  refine isChartEntire_of_fixed
    ((compactBlockMap (B := permutedShape B σ) (π := permutedBlocks σ Y)
      (π' := permutedBlocks σ J) (fun i => q (σ⁻¹ i))).comp (inverseCompactChart 0 E))
    (fun t f => ?_)
  rw [LinearMap.comp_apply, hinv t f]
  rfl

end RowCharts

section Algebra

variable {X Y Z Yd Yt Jt Jσ : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
  [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Yd] [Module ℂ Yd]
  [AddCommGroup Yt] [Module ℂ Yt] [AddCommGroup Jt] [Module ℂ Jt] [AddCommGroup Jσ]
  [Module ℂ Jσ]

/-- The bookkeeping of denominators in the rectangle at one parameter: the cocycle
relation, the identification of the middle operator and the comparison of the rows give
the identity of the two composites after multiplication by the denominators. -/
theorem rectangle_cleared (r₁ : X →ₗ[ℂ] Y) (r₂ : Y →ₗ[ℂ] Z) (r₃ : X →ₗ[ℂ] Z)
    (c₁ : Y →ₗ[ℂ] Yd) (c₂ : Z →ₗ[ℂ] Yt) (pn : Yd →ₗ[ℂ] Yt) (d : Yd →ₗ[ℂ] Jt)
    (d' : Yt →ₗ[ℂ] Jσ) (rn : Jt →ₗ[ℂ] Jσ) (a₁ a₂ a₃ b : ℂ)
    (hC : ∀ x, a₃ • r₂ (r₁ x) = (a₁ * a₂) • r₃ x)
    (hT : ∀ y, c₂ (r₂ y) = pn (c₁ y))
    (hR : ∀ y, b • d' (pn y) = a₂ • rn (d y)) (x : X) :
    a₂ • ((a₁ * b) • d' (c₂ (r₃ x))) = a₂ • (a₃ • rn (d (c₁ (r₁ x)))) := by
  calc a₂ • ((a₁ * b) • d' (c₂ (r₃ x))) = b • d' (c₂ ((a₁ * a₂) • r₃ x)) := by
        simp only [map_smul, smul_smul]; congr 1; ring
    _ = b • d' (c₂ (a₃ • r₂ (r₁ x))) := by rw [hC]
    _ = a₃ • (b • d' (pn (c₁ (r₁ x)))) := by
        simp only [map_smul, smul_smul, hT]; congr 1; ring
    _ = a₃ • (a₂ • rn (d (c₁ (r₁ x)))) := by rw [hR]
    _ = a₂ • (a₃ • rn (d (c₁ (r₁ x)))) := smul_comm _ _ _

/-- Removing the nonzero denominators at the base point. -/
theorem rectangle_values (r₁ V₁ : X →ₗ[ℂ] Y) (r₃ V₃ : X →ₗ[ℂ] Z) (c₁ : Y →ₗ[ℂ] Yd)
    (c₂ : Z →ₗ[ℂ] Yt) (d : Yd →ₗ[ℂ] Jt) (d' : Yt →ₗ[ℂ] Jσ) (rn VR : Jt →ₗ[ℂ] Jσ)
    (a₁ a₃ b : ℂ) (h₁ : a₁ ≠ 0) (h₃ : a₃ ≠ 0) (hb : b ≠ 0) (hr₁ : ∀ x, r₁ x = a₁ • V₁ x)
    (hr₃ : ∀ x, r₃ x = a₃ • V₃ x) (hrn : ∀ y, rn y = b • VR y) (x : X)
    (h : (a₁ * b) • d' (c₂ (r₃ x)) = a₃ • rn (d (c₁ (r₁ x)))) :
    d' (c₂ (V₃ x)) = VR (d (c₁ (V₁ x))) := by
  have hne : a₁ * b * a₃ ≠ 0 := mul_ne_zero (mul_ne_zero h₁ hb) h₃
  have e₁ : (a₁ * b * a₃) • d' (c₂ (V₃ x)) = (a₁ * b) • d' (c₂ (r₃ x)) := by
    simp only [hr₃, map_smul]
    module
  have e₂ : (a₁ * b * a₃) • VR (d (c₁ (V₁ x))) = a₃ • rn (d (c₁ (r₁ x))) := by
    simp only [hr₁, hrn, map_smul]
    module
  exact smul_right_injective _ hne (e₁.trans (h.trans e₂.symm))

end Algebra

section Restriction

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

/-- Parameters that are a translate of a coordinate selection are affine. -/
theorem affine_of_index {κ ι : Type} [Fintype κ] [DecidableEq κ] (g : ι → κ) (c : ι → ℂ)
    (t : κ → ℂ) :
    (fun i => t (g i) + c i) =
      fun i => c i + ∑ k, ((if g i = k then 1 else 0 : ℤ) : ℂ) * t k := by
  funext i
  rw [add_comm]
  congr 1
  simp

/-- A normalized operator that is holomorphic at the image of a point under an affine
parameter map has a restricted presentation along that map, regular at the point, whose
numerator there is its denominator times the value. -/
theorem exists_restricted_value {N : ℕ} {D : BlockShape N}
    {π : Blocks.{u, max u v} F.canonicalTopologicalData D} {σ : Equiv.Perm (Fin D.length)}
    {κ : Type} [Fintype κ] (θ : (κ → ℂ) → Fin D.length → ℂ) (c : Fin D.length → ℂ)
    (m : Fin D.length → κ → ℤ) (hθ : ∀ t, θ t = fun i => c i + ∑ k, (m i k : ℂ) * t k)
    (t₀ : κ → ℂ) (hH : IsNormalizedHolomorphicAt.{u, v} F ψ ν σ π (θ t₀)) :
    ∃ R : RationalFamily π (permutedBlocks σ π) θ (fun t => permutedParameter σ (θ t)),
      IsRestrictedPresentation (IsNormalizedPresentation.{u, v} F ψ ν σ π) θ R ∧
      R.IsRegularAt t₀ ∧ ∃ V, IsNormalizedValue.{u, v} F ψ ν σ π (θ t₀) V ∧
        R.num t₀ = R.denAt t₀ • V := by
  obtain ⟨P₀, hP₀, hreg⟩ := hH
  have hR := P₀.isRestrictionOf_affineRestrict θ c m hθ ⟨t₀, hreg⟩
  refine ⟨P₀.affineRestrict θ c m hθ ⟨t₀, hreg⟩, ⟨P₀, hP₀, hR⟩, ?_, P₀.value (θ t₀),
    ⟨P₀, hP₀, hreg, rfl⟩, RationalFamily.num_eq_smul_value_of_isRestrictionOf hR hreg⟩
  change (P₀.affineRestrict θ c m hθ ⟨t₀, hreg⟩).denAt t₀ ≠ 0
  rw [P₀.denAt_affineRestrict]
  exact hreg

end Restriction

section Core

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

local notation "𝕋" => F.canonicalTopologicalData

/-- Sorting by `r⁻¹` and then permuting by `τ * r` permutes by `τ`: shapes. -/
theorem permutedShape_sort_mul {N : ℕ} (D : BlockShape N) (τ r : Equiv.Perm (Fin D.length)) :
    permutedShape (permutedShape D r⁻¹) (τ * r) = permutedShape D τ := by
  refine BlockShape.ext_of_size rfl fun i => ?_
  change D.size (r⁻¹⁻¹ ((τ * r)⁻¹ i)) = D.size (τ⁻¹ i)
  exact congrArg D.size (perm_sort_mul_apply τ r i)

/-- Sorting by `r⁻¹` and then permuting by `τ * r` permutes by `τ`: blocks. -/
theorem permutedBlocks_sort_mul_heq {N : ℕ} {D : BlockShape N}
    (π : Blocks.{u, max u v} 𝕋 D) (τ r : Equiv.Perm (Fin D.length)) :
    HEq (permutedBlocks (B := permutedShape D r⁻¹) (τ * r) (permutedBlocks r⁻¹ π))
      (permutedBlocks τ π) := by
  apply blocks_heq_of_cast 𝕋 (permutedShape_sort_mul D τ r)
  intro i
  exact congr_arg_heq π (perm_sort_mul_apply τ r i)

/-- Sorting by `r⁻¹` and then permuting by `τ * r` permutes by `τ`: parameters. -/
theorem permutedParameter_sort_mul_heq {N : ℕ} {D : BlockShape N} (s : Fin D.length → ℂ)
    (τ r : Equiv.Perm (Fin D.length)) :
    HEq (permutedParameter (B := permutedShape D r⁻¹) (τ * r) (permutedParameter r⁻¹ s))
      (permutedParameter τ s) := by
  apply params_heq_of_cast (permutedShape_sort_mul D τ r)
  intro i
  exact congrArg s (perm_sort_mul_apply τ r i)

set_option maxHeartbeats 4000000 in
/-- The middle rectangle for general tempered blocks `π` on a shape `D`, a weakly
decreasing order `r` at the base point `u t₀` of an affine family of parameters `u`, a
permutation `τ`, and maps `d t`, `d' t` out of `I(π, u t)` and `I(τπ, τ u t)` that act on
compact charts by entire families. If a presentation `Q` regular at `t₀` and the
restricted normalized family `P` of `τ` along `u` satisfy `Q.den • d' ∘ P.num =
P.den • Q.num ∘ d`, then `d' (W f) = Q(t₀) (d (A f))` for the reordering value `A` of
`r` and the normalized map `W` for `τ * r` out of the sorted data. -/
theorem rectangle_core {N : ℕ} (D : BlockShape N) (π : Blocks.{u, max u v} 𝕋 D)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation)
    (τ r : Equiv.Perm (Fin D.length)) {κ : Type} [Fintype κ]
    (u : (κ → ℂ) → Fin D.length → ℂ) (c : Fin D.length → ℂ) (m : Fin D.length → κ → ℤ)
    (hu : ∀ t, permutedParameter (B := D) r⁻¹ (u t) = fun i => c i + ∑ k, (m i k : ℂ) * t k)
    (t₀ : κ → ℂ) (hr : Antitone (fun i => (u t₀ (r i)).re))
    {E E' : BlockShape N} {ρ : Blocks.{u, max u v} 𝕋 E} {ρ' : Blocks.{u, max u v} 𝕋 E'}
    {φ : (κ → ℂ) → Fin E.length → ℂ} {φ' : (κ → ℂ) → Fin E'.length → ℂ}
    (d : ∀ t, InducedMap 𝕋 D π (u t) ρ (φ t))
    (d' : ∀ t, InducedMap 𝕋 (permutedShape D τ) (permutedBlocks τ π)
      (permutedParameter τ (u t)) ρ' (φ' t))
    (hd : IsChartEntire (θ := u) (θ' := φ) (fun t x => d t x))
    (hd' : IsChartEntire (θ := fun t => permutedParameter τ (u t)) (θ' := φ')
      (fun t x => d' t x))
    (Q : RationalFamily ρ ρ' φ φ') (hQ : Q.IsRegularAt t₀)
    (P : RationalFamily π (permutedBlocks τ π) u (fun t => permutedParameter τ (u t)))
    (hP : IsRestrictedPresentation (IsNormalizedPresentation.{u, v} F ψ ν τ π) u P)
    (hRC : ∀ t y, Q.denAt t • d' t (P.num t y) = P.denAt t • Q.num t (d t y))
    (A : ReorderingMap F D π (u t₀) r)
    (hA : IsReorderingValue.{u, v} F D π (u t₀) r ψ ν A)
    (W : InducedMap 𝕋 (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π)
      (permutedParameter r⁻¹ (u t₀)) (permutedBlocks τ π) (permutedParameter τ (u t₀)))
    (hW : IsNormalizedTo.{u, v} F ψ ν (B := permutedShape D r⁻¹) (τ * r) W)
    (f : induced 𝕋 (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π)
      (permutedParameter r⁻¹ (u t₀))) :
    d' t₀ (W f) = Q.value t₀ (d t₀ (A f)) := by
  let := F.canonicalTopologicalData.topology
  have hπ₀ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (permutedBlocks r⁻¹ π i).representation ∧
        (permutedBlocks r⁻¹ π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (permutedBlocks r⁻¹ π i).representation :=
    fun i => hπ _
  have hs₀ : Antitone (fun i => (permutedParameter (B := D) r⁻¹ (u t₀) i).re) := by
    intro i j hij
    change (u t₀ ((r⁻¹)⁻¹ j)).re ≤ (u t₀ ((r⁻¹)⁻¹ i)).re
    rw [inv_inv]
    exact hr hij
  -- the operators for `r` and `τ * r` on the sorted data, regular at `t₀`
  obtain ⟨R₁, hR₁, hreg₁, V₁, hV₁, hnum₁⟩ := exists_restricted_value.{u, v} F ψ ν
    (π := permutedBlocks r⁻¹ π) (σ := r) (fun t => permutedParameter (B := D) r⁻¹ (u t))
    c m hu t₀ (normalizedHolomorphic_of_antitone.{u, v} F ψ ν _ hπ₀ _ hs₀ r).1
  obtain ⟨R₃, hR₃, hreg₃, V₃, hV₃, hnum₃⟩ := exists_restricted_value.{u, v} F ψ ν
    (π := permutedBlocks r⁻¹ π) (σ := τ * r) (fun t => permutedParameter (B := D) r⁻¹ (u t))
    c m hu t₀ (normalizedHolomorphic_of_antitone.{u, v} F ψ ν _ hπ₀ _ hs₀ (τ * r)).1
  -- the operator for `τ`, transported to the data obtained by undoing the sort
  obtain ⟨R₂, hR₂, hden, hnum₂⟩ := exists_restrictedPresentation_transport.{u, v} F ψ ν
    (permutedShape_undoSort D r).symm (permutedBlocks_undoSort_heq 𝕋 D r π).symm
    (σ₁ := τ) (σ₂ := τ) HEq.rfl
    (θ₂ := fun t => permutedParameter (B := permutedShape D r⁻¹) r
      (permutedParameter (B := D) r⁻¹ (u t)))
    (heq_of_eq (funext fun t => (permutedParameter_undoSort D r (u t)).symm)) P hP
  have hC := restrictedCocycle normalizedCocycle ψ ν (permutedBlocks r⁻¹ π)
    (fun i => ⟨(hπ₀ i).1, (hπ₀ i).2.1⟩) r τ (fun t => permutedParameter (B := D) r⁻¹ (u t))
    R₁ R₂ R₃ hR₁ hR₂ hR₃
  have hT : ∀ t z, inducedCast 𝕋 (permutedShape_sort_mul D τ r)
      (permutedBlocks_sort_mul_heq F π τ r) (permutedParameter_sort_mul_heq (u t) τ r)
        (R₂.num t z) =
      P.num t (inducedCast 𝕋 (permutedShape_undoSort D r) (permutedBlocks_undoSort_heq 𝕋 D r π)
        (heq_of_eq (permutedParameter_undoSort D r (u t))) z) := by
    intro t z
    apply eq_of_heq
    exact (inducedCast_heq (T := 𝕋) _ _ _ _).trans
      (hnum₂ t _ z (inducedCast_heq (T := 𝕋) _ _ _ z))
  have hden' : ∀ t, R₂.denAt t = P.denAt t := fun t => by
    change regularEval 𝕋 R₂.den t = regularEval 𝕋 P.den t
    rw [hden]
  -- the cleared identity at every parameter
  have hcl : ∀ t x, P.denAt t • ((R₁.denAt t * Q.denAt t) •
        d' t (inducedCast 𝕋 (permutedShape_sort_mul D τ r)
          (permutedBlocks_sort_mul_heq F π τ r) (permutedParameter_sort_mul_heq (u t) τ r)
            (R₃.num t x))) =
      P.denAt t • (R₃.denAt t • Q.num t (d t (inducedCast 𝕋 (permutedShape_undoSort D r)
        (permutedBlocks_undoSort_heq 𝕋 D r π)
          (heq_of_eq (permutedParameter_undoSort D r (u t))) (R₁.num t x)))) := by
    intro t x
    refine rectangle_cleared (R₁.num t).toLinearMap (R₂.num t).toLinearMap
      (R₃.num t).toLinearMap
      (inducedCast 𝕋 (permutedShape_undoSort D r) (permutedBlocks_undoSort_heq 𝕋 D r π)
        (heq_of_eq (permutedParameter_undoSort D r (u t)))).toLinearEquiv.toLinearMap
      (inducedCast 𝕋 (permutedShape_sort_mul D τ r) (permutedBlocks_sort_mul_heq F π τ r)
        (permutedParameter_sort_mul_heq (u t) τ r)).toLinearEquiv.toLinearMap
      (P.num t).toLinearMap (d t).toLinearMap (d' t).toLinearMap (Q.num t).toLinearMap
      (R₁.denAt t) (P.denAt t) (R₃.denAt t) (Q.denAt t) (fun y => ?_) (fun y => hT t y)
      (fun y => hRC t y) x
    rw [← hden' t]
    exact congrArg (fun g => g y) (hC t)
  -- cancellation of the denominator of the operator for `τ`
  have hα := (((isChartEntire_num R₃).comp (isChartEntire_inducedCast (T := 𝕋)
    (permutedShape_sort_mul D τ r) (permutedBlocks_sort_mul_heq F π τ r)
    (fun t => permutedParameter_sort_mul_heq (u t) τ r))).comp hd').smul
    ((isEntire_regularEval _ R₁.den).mul (isEntire_regularEval _ Q.den))
  have hβ := ((((isChartEntire_num R₁).comp (isChartEntire_inducedCast (T := 𝕋)
    (permutedShape_undoSort D r) (permutedBlocks_undoSort_heq 𝕋 D r π)
    (fun t => heq_of_eq (permutedParameter_undoSort D r (u t))))).comp hd).comp
    (isChartEntire_num Q)).smul (isEntire_regularEval _ R₃.den)
  have hfin := IsChartEntire.eq_of_smul_eq hα hβ (isEntire_regularEval _ P.den)
    P.den_ne_zero hcl t₀
  -- the values at the base point
  obtain ⟨R, hR, rfl⟩ := hA
  obtain ⟨h₁, h₂, h₃, R', hR', rfl⟩ := hW
  obtain rfl := hR.unique hV₁
  obtain rfl := hR'.unique hV₃
  exact rectangle_values (R₁.num t₀).toLinearMap R.toLinearMap (R₃.num t₀).toLinearMap
    R'.toLinearMap
    (inducedCast 𝕋 (permutedShape_undoSort D r) (permutedBlocks_undoSort_heq 𝕋 D r π)
      (heq_of_eq (permutedParameter_undoSort D r (u t₀)))).toLinearEquiv.toLinearMap
    (inducedCast 𝕋 h₁ h₂ h₃).toLinearEquiv.toLinearMap
    (d t₀).toLinearMap (d' t₀).toLinearMap (Q.num t₀).toLinearMap (Q.value t₀).toLinearMap
    (R₁.denAt t₀) (R₃.denAt t₀) (Q.denAt t₀) hreg₁ hreg₃ hQ
    (fun x => congrArg (fun g => g x) hnum₁) (fun x => congrArg (fun g => g x) hnum₃)
    (fun y => congrArg (fun g => g y) (Q.num_eq_smul_value hQ)) f (hfin f)

end Core

section Assembly

set_option maxHeartbeats 1000000 in
/-- The middle rectangle of AGIKMS, Theorem 3.4.2, follows from the row comparison:
existence and uniqueness of the four values come from the regular path between the two
global orders, from unitarity of the quotients and from the reordering values; the
identity is `rectangle_core` for the outer variable `t` along the refined parameters,
with the presentation of the normalized fine operator given by the row comparison. -/
theorem middleRectangle_of_rowComparison (hrow : RowComparisonStatement.{u, v}) :
    MiddleRectangleStatement.{u, v} := by
  intro p _ F ψ ν n B S δ v J hT hv hJ q σ r r' hr hr'
  let := F.canonicalTopologicalData.topology
  have hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (firstBlocks F B S δ i).representation ∧
        (firstBlocks F B S δ i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (firstBlocks F B S δ i).representation :=
    fun i => hT _ _
  have hJ' : ∀ g, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (J g).representation ∧ (J g).IsAdmissible ∧
        IsUnitarizable (J g).representation := fun g =>
    ⟨(hJ g).1.1, (CuspidalSupport.cuspidalEmbedding F F.canonicalTopologicalData (B.size g)
      (J g) (hJ g).1.1).1, (hJ g).2⟩
  have hup := acrossOrders_bijective.{u, v} F ψ ν (B.flatten S) (firstBlocks F B S δ)
    (firstParameter B S v) (refinedPermutation B S σ) r r' hπ hr hr'
  have hquot := quotientValue_existsUnique.{u, v} F ψ ν J hJ' σ
  have hA := reorderingNonzero.{u, v} F ψ ν (B.flatten S) (firstBlocks F B S δ)
    (firstParameter B S v) r hπ hr
  have hA' := reorderingNonzero.{u, v} F ψ ν
    (permutedShape (B.flatten S) (refinedPermutation B S σ))
    (permutedBlocks (refinedPermutation B S σ) (firstBlocks F B S δ))
    (permutedParameter (refinedPermutation B S σ) (firstParameter B S v)) r'
    (fun i => hπ _) hr'
  dsimp only [MiddleRectangle]
  refine ⟨hup.1, hquot.1, hA.1, hA'.1, fun U R hU hR =>
    ⟨hup.2 U hU, hquot.2 R hR, fun A A' hAv hA'v f => ?_⟩⟩
  have hrow' := hrow F ψ ν B S δ v J hT hv (fun g => (hJ g).1) σ
  dsimp only at hrow'
  obtain ⟨⟨P, hP⟩, hpres⟩ := hrow'
  obtain ⟨Q, hQ, hQreg⟩ :=
    (unitaryIsomorphism.{u, v} p F ψ ν n B J hJ' σ 0 (fun ij _ => by simp)).1
  rw [hR.unique ⟨Q, hQ, hQreg, rfl⟩]
  let g : Fin (B.flatten S).length → Fin B.length := fun i =>
    ((B.flattenBlockEquiv S).symm (r⁻¹⁻¹ i)).1
  let c : Fin (B.flatten S).length → ℂ := fun i =>
    (v ((B.flattenBlockEquiv S).symm (r⁻¹⁻¹ i)).1 ((B.flattenBlockEquiv S).symm (r⁻¹⁻¹ i)).2 :
      ℂ)
  have hu : ∀ t : Fin B.length → ℂ,
      permutedParameter (B := B.flatten S) r⁻¹ (refinedParameter B S v t) =
        fun i => c i + ∑ k, (((if g i = k then 1 else 0 : ℤ)) : ℂ) * t k := fun t =>
    (show permutedParameter (B := B.flatten S) r⁻¹ (refinedParameter B S v t) =
      fun i => t (g i) + c i from rfl).trans (affine_of_index g c t)
  have hd := isChartEntire_fromRows.{u, v} F B S δ v J q
  have hd' := isChartEntire_fromPermutedRows.{u, v} F B S δ v J q σ
  have hW := acrossOrders_comp_reordering.{u, v} F ψ ν (B.flatten S) (firstBlocks F B S δ)
    (firstParameter B S v) (refinedPermutation B S σ) r r' hπ hr U A' hU hA'v
  have key := rectangle_core.{u, v} F ψ ν (B.flatten S) (firstBlocks F B S δ) hπ
    (refinedPermutation B S σ) r (κ := Fin B.length) (refinedParameter B S v) c
    (fun i k => if g i = k then (1 : ℤ) else 0) hu 0 hr
    (fun t => fromRows.{u, v} F B S δ v J q t)
    (fun t => fromPermutedRows.{u, v} F B S δ v J q σ t) hd hd'
    Q hQreg P hP (hpres q P hP Q hQ) A hAv _ hW f
  exact key

/-- AGIKMS, Theorem 3.4.2, middle rectangle: the two refined paths agree after the
specialization `t = t₀`, without evaluating the dotted arrow at the singular point. -/
theorem middleRectangle : MiddleRectangleStatement.{u, v} :=
  middleRectangle_of_rowComparison rowComparison.{u, v}

end Assembly

end Langlands.Endoscopy.TwistedGL
