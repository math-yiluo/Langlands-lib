import Langlands.Representation.RealReductive.CompactCartanCentralCharacter
import Langlands.Representation.RealReductive.CompactLieTraceCasimir
import Mathlib.Data.Finset.Sort

/-! # The root-space basis of the complexified compact Lie algebra -/

noncomputable section

open LieModule Langlands.Algebra.HarishChandra
open scoped TensorProduct

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "L" => R.complexLieAlgebra
local notation "K" => R.kAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱

theorem complexCartanSubalgebra_le_kAlgebra (h𝔱 : R.IsCompactCartan 𝔱) : H ≤ K := by
  intro Y hY
  apply R.mem_kAlgebra_iff_complexLieCartan.mpr
  have h := R.complexCartan_ext (f := (R.complexLieCartan : L →ₗ[ℂ] L).comp
    (R.complexCartanSubalgebra 𝔱).incl.toLinearMap)
    (g := (R.complexCartanSubalgebra 𝔱).incl.toLinearMap) (fun X => by
      change R.complexLieCartan (R.complexCartanOne X : L) = (R.complexCartanOne X : L)
      rw [R.coe_complexCartanOne, R.complexLieCartan_tmul,
        R.mem_realKAlgebra_iff_lieCartan.mp (h𝔱.2 X.2)])
  exact LinearMap.congr_fun h ⟨Y, hY⟩

/-- The complex Cartan subalgebra viewed inside the complexified compact Lie algebra. -/
def complexCartanInK (h𝔱 : R.IsCompactCartan 𝔱) : LieSubalgebra ℂ K :=
  (LieSubalgebra.inclusion (R.complexCartanSubalgebra_le_kAlgebra h𝔱)).range

/-- The identification of the Cartan in the ambient and compact Lie algebras. -/
def complexCartanInKEquiv (h𝔱 : R.IsCompactCartan 𝔱) : H ≃ₗ⁅ℂ⁆ R.complexCartanInK h𝔱 :=
  LieEquiv.ofInjective _ (LieSubalgebra.inclusion_injective _)

theorem coe_complexCartanInKEquiv (h𝔱 : R.IsCompactCartan 𝔱) (Y : H) :
    ((R.complexCartanInKEquiv h𝔱 Y : K) : L) = (Y : L) :=
  rfl

/-- The compact roots among the roots of the chosen positive system. -/
def compactPositiveRoots (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) : Set (𝔱 →ₗ[ℝ] ℂ) :=
  {α ∈ Δ | R.IsCompactRoot 𝔱 α}

private theorem rootSpace_eq_span_of_ne_zero (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : α ≠ 0) {Y : L}
    (hY : Y ∈ R.rootSpace 𝔱 α) (hY₀ : Y ≠ 0) :
    R.rootSpace 𝔱 α = ℂ ∙ Y := by
  have hroot : R.IsRoot 𝔱 α := ⟨hα, (Submodule.ne_bot_iff _).mpr ⟨Y, hY, hY₀⟩⟩
  exact eq_span_singleton_of_mem_of_finrank_eq_one
    (R.finrank_cartanRootSpace_eq_one h𝔱.isThetaStableCartan hroot) hY hY₀

/-- A nonzero vector in a nonzero root space lies in the compact algebra
exactly when the root is compact. -/
theorem isCompactRoot_iff_mem_kAlgebra_of_rootVector (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : α ≠ 0) {Y : L}
    (hY : Y ∈ R.rootSpace 𝔱 α) (hY₀ : Y ≠ 0) :
    R.IsCompactRoot 𝔱 α ↔ Y ∈ K := by
  refine ⟨fun h => h.2 hY, fun h => ?_⟩
  refine ⟨⟨hα, (Submodule.ne_bot_iff _).mpr ⟨Y, hY, hY₀⟩⟩, ?_⟩
  rw [R.rootSpace_eq_span_of_ne_zero h𝔱 hα hY hY₀]
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr h

open private mem_complexCartanSubalgebra_of_zeroRoot from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter

private theorem complexLieCartan_rootVector (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} {Y : L} (hY : Y ∈ R.rootSpace 𝔱 α) (hY₀ : Y ≠ 0) :
    R.complexLieCartan Y = Y ∨ R.complexLieCartan Y = -Y := by
  by_cases hα : α = 0
  · subst α
    exact Or.inl (R.mem_kAlgebra_iff_complexLieCartan.mp
      (R.complexCartanSubalgebra_le_kAlgebra h𝔱
        (mem_complexCartanSubalgebra_of_zeroRoot R h𝔱.1 hY)))
  · have hJ : R.complexLieCartan Y ∈ R.rootSpace 𝔱 α := by
      apply (R.mem_rootSpace 𝔱).mpr
      intro X
      have h := R.complexLieCartan.map_lie ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) Y
      rw [(R.mem_rootSpace 𝔱).mp hY X, map_smul, R.complexLieCartan_tmul,
        R.mem_realKAlgebra_iff_lieCartan.mp (h𝔱.2 X.2)] at h
      exact h.symm
    rw [R.rootSpace_eq_span_of_ne_zero h𝔱 hα hY hY₀] at hJ
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hJ
    have hc₂ : c * c = 1 := by
      apply smul_left_injective ℂ hY₀
      change (c * c) • Y = (1 : ℂ) • Y
      calc
        (c * c) • Y = c • R.complexLieCartan Y := by rw [mul_smul, hc]
        _ = R.complexLieCartan (c • Y) := (map_smul R.complexLieCartan c Y).symm
        _ = (1 : ℂ) • Y := by rw [hc, R.complexLieCartan_involutive Y, one_smul]
    rcases mul_self_eq_one_iff.mp hc₂ with rfl | rfl
    · exact Or.inl (hc.symm.trans (one_smul _ _))
    · exact Or.inr (hc.symm.trans (neg_one_smul _ _))

/-- The ordered basis of the compact Lie algebra is obtained from the ambient
Cartan root basis by retaining the fixed vectors of the involution. -/
theorem exists_sortedWeightBasis_kAlgebra (h𝔱 : R.IsCompactCartan 𝔱)
    (X₀ : 𝔱) (hX₀ : R.IsRegularElement 𝔱 X₀)
    (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀) :
    let e := R.complexCartanInKEquiv h𝔱
    ∃ (S : SortedWeightBasis (R.complexCartanInK h𝔱) (e (-Complex.I • R.complexCartanOne X₀)))
      (α : Fin S.n → 𝔱 →ₗ[ℝ] ℂ),
      (∀ i Y, S.w i (e Y) = R.complexCartanForm (α i) Y) ∧
      (∀ i, ((S.b i : K) : L) ∈ R.rootSpace 𝔱 (α i)) ∧
      (∀ i, 0 < realWeight S.w (e (-Complex.I • R.complexCartanOne X₀)) i ↔
        α i ∈ R.compactPositiveRoots Δ) ∧
      ∀ β ∈ R.compactPositiveRoots Δ, ∃ i, α i = β := by
  classical
  let e := R.complexCartanInKEquiv h𝔱
  let X := -Complex.I • R.complexCartanOne X₀
  obtain ⟨T, α, hw, hb, hcover⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let p (i : Fin T.n) := T.b i ∈ K
  obtain ⟨c, hc⟩ := R.exists_basis_kAlgebra_of_cartanEigenbasis T.b p
    (fun i hi => R.mem_kAlgebra_iff_complexLieCartan.mp hi)
    (fun i hi => (R.complexLieCartan_rootVector h𝔱 (hb i) (T.b.ne_zero i)).resolve_left
      (fun h => hi (R.mem_kAlgebra_iff_complexLieCartan.mpr h)))
  let J := Finset.univ.filter p
  let f : Fin J.card ≃ {i // p i} := (J.orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight (fun i => by simp [J]))
  let b := c.reindex f.symm
  let w (i : Fin J.card) (Y : R.complexCartanInK h𝔱) := T.w (f i) (e.symm Y)
  have hmono : Monotone fun i => (f i : Fin T.n) := (J.orderEmbOfFin rfl).monotone
  have hb' (i : Fin J.card) : ((b i : K) : L) = T.b (f i) := by
    change ((c.reindex f.symm i : K) : L) = T.b (f i)
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, hc]
  have hreal (i : Fin J.card) : realWeight w (e X) i = realWeight T.w X (f i) := by
    change (T.w (f i) (e.symm (e X))).re = _
    rw [e.symm_apply_apply]
    rfl
  let S : SortedWeightBasis (R.complexCartanInK h𝔱) (e X) :=
    { n := J.card
      b := b
      w := w
      mem := fun i => by
        apply (mem_weightSpace _ _).mpr
        intro Y
        obtain ⟨Z, rfl⟩ := e.surjective Y
        apply Subtype.ext
        change ⁅((e Z : K) : L), ((b i : K) : L)⁆ = w i (e Z) • ((b i : K) : L)
        rw [R.coe_complexCartanInKEquiv, hb']
        simpa only [w, e.symm_apply_apply] using T.lie_eq (f i) Z
      antitone := fun i j hij => by
        rw [hreal, hreal]
        exact T.antitone (hmono hij)
      zero := fun i hi => by
        have h := T.zero (f i) ((hreal i).symm.trans hi)
        refine ⟨⟨⟨T.b (f i), h.1⟩, ?_⟩, ?_⟩
        · exact Subtype.ext (hb' i).symm
        · funext Y
          change T.w (f i) (e.symm Y) = 0
          rw [h.2]
          rfl
      line := fun i j hi hij => by
        apply f.injective
        apply Subtype.ext
        apply T.line _ _
        · intro hz
          apply hi
          funext Y
          change T.w (f i) (e.symm Y) = 0
          rw [hz]
          rfl
        · funext Z
          have h := congrFun hij (e Z)
          simpa only [w, e.symm_apply_apply] using h }
  refine ⟨S, fun i => α (f i), ?_, ?_, ?_, ?_⟩
  · intro i Y
    change T.w (f i) (e.symm (e Y)) = R.complexCartanForm (α (f i)) Y
    rw [e.symm_apply_apply, hw]
  · intro i
    change ((b i : K) : L) ∈ R.rootSpace 𝔱 (α (f i))
    rw [hb']
    exact hb (f i)
  · intro i
    change 0 < realWeight w (e X) i ↔ α (f i) ∈ R.compactPositiveRoots Δ
    rw [hreal, R.sortedWeightBasis_realWeight_pos_iff hΔX₀ T hw hb]
    refine ⟨fun hi => ⟨hi, ?_⟩, fun hi => hi.1⟩
    have hroot := (show α (f i) ∈ R.positiveRootsOf 𝔱 X₀ from hΔX₀ ▸ hi).1
    exact (R.isCompactRoot_iff_mem_kAlgebra_of_rootVector h𝔱
      hroot.1 (hb (f i)) (T.b.ne_zero (f i))).mpr (f i).2
  · intro β hβ
    obtain ⟨i, hi⟩ := hcover β hβ.2.1
    let j : {i // p i} := ⟨i, hβ.2.2 (hi ▸ hb i)⟩
    refine ⟨f.symm j, ?_⟩
    change α (f (f.symm j)) = β
    rw [f.apply_symm_apply]
    exact hi

end Langlands.RealReductive.RealReductiveGroup
