import Langlands.Representation.RealReductive.Bridge.SimilitudeIdentityComponent
import Langlands.Representation.RealReductive.CompactCartanConjugacy
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof
import Langlands.Representation.RealReductive.DiscreteSeriesCartanExpansionReductionStatement
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesConnected
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesConjugation

/-!
# Limit-of-discrete-series data on an elliptic Cartan

For connected `⁰G`, the limit of discrete series on its identity component can be presented on the
compact Cartan subalgebra `𝔥 ∩ ⁰𝔤`. A regular element for the resulting positive system selects a
positive system of the ambient roots of `𝔥`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]

private def cartanTransport {L L' : LieSubalgebra ℝ 𝔸} (h : L = L')
    (𝔱 : LieSubalgebra ℝ L) : LieSubalgebra ℝ L' :=
  h ▸ 𝔱

private def cartanTransportEquiv {L L' : LieSubalgebra ℝ 𝔸} (h : L = L')
    (𝔱 : LieSubalgebra ℝ L) : cartanTransport h 𝔱 ≃ₗ[ℝ] 𝔱 := by
  subst L'
  exact LinearEquiv.refl ℝ 𝔱

private theorem coe_cartanTransportEquiv {L L' : LieSubalgebra ℝ 𝔸} (h : L = L')
    (𝔱 : LieSubalgebra ℝ L) (X : cartanTransport h 𝔱) :
    ((cartanTransportEquiv h 𝔱 X : L) : 𝔸) = ((X : L') : 𝔸) := by
  subst L'
  rfl

private theorem isCartanSubalgebra_transport {L L' : LieSubalgebra ℝ 𝔸} (h : L = L')
    {𝔱 : LieSubalgebra ℝ L} (h𝔱 : 𝔱.IsCartanSubalgebra) :
    (cartanTransport h 𝔱).IsCartanSubalgebra := by
  subst L'
  exact h𝔱

private theorem rootCriterion_transport {L L' : LieSubalgebra ℝ 𝔸} (h : L = L')
    (𝔱 : LieSubalgebra ℝ L) (α : cartanTransport h 𝔱 →ₗ[ℝ] ℂ) :
    let β := α ∘ₗ (cartanTransportEquiv h 𝔱).symm.toLinearMap
    (α ≠ 0 ∧ ∃ Y : ℂ ⊗[ℝ] L',
      (∀ X : cartanTransport h 𝔱, ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : L'), Y⁆ = α X • Y) ∧
      Y ≠ 0) ↔
    (β ≠ 0 ∧ ∃ Y : ℂ ⊗[ℝ] L,
      (∀ X : 𝔱, ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : L), Y⁆ = β X • Y) ∧ Y ≠ 0) := by
  subst L'
  rfl

variable [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Imaginary evaluation on an element of the Cartan determines a positive root system if it
is nonzero on every root. The given system provides a finite set of all roots. -/
private theorem exists_isCartanPositiveSystem_of_im_ne_zero {R : RealReductiveGroup 𝔸 G}
    {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (Y : 𝔥)
    (hY : ∀ α, R.IsCartanRoot 𝔥 α → (α Y).im ≠ 0) :
    ∃ P₀ : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P₀ ∧
      ∀ α, α ∈ P₀ ↔ R.IsCartanRoot 𝔥 α ∧ 0 < (α Y).im := by
  classical
  let P₀ := (P ∪ P.image Neg.neg).filter (fun α => 0 < (α Y).im)
  have hneg (α : 𝔥 →ₗ[ℝ] ℂ) :
      R.IsCartanRoot 𝔥 (-α) ↔ R.IsCartanRoot 𝔥 α := by
    rw [hP.1 (-α), hP.1 α, neg_neg, or_comm]
  have hmem (α : 𝔥 →ₗ[ℝ] ℂ) :
      α ∈ P₀ ↔ R.IsCartanRoot 𝔥 α ∧ 0 < (α Y).im := by
    simp only [P₀, Finset.mem_filter, Finset.mem_union, Finset.mem_image, hP.1]
    rw [and_congr_left_iff]
    intro _
    constructor
    · rintro (h | ⟨β, hβ, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (by rwa [neg_neg])
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨-α, h, neg_neg α⟩
  refine ⟨P₀, ⟨fun α => ?_, fun α => ?_, fun α => ?_⟩, hmem⟩
  · rw [hmem, hmem, hneg, LinearMap.neg_apply, Complex.neg_im]
    constructor
    · intro hroot
      rcases lt_or_gt_of_ne (hY α hroot) with hlt | hgt
      · exact Or.inr ⟨hroot, neg_pos.mpr hlt⟩
      · exact Or.inl ⟨hroot, hgt⟩
    · exact fun h => h.elim And.left And.left
  · simp only [hmem, LinearMap.neg_apply, Complex.neg_im]
    exact fun hα hα' => (not_lt_of_ge (neg_nonpos.mpr hα.2.le)) hα'.2
  · intro hα β hβ hroot
    exact (hmem _).2 ⟨hroot, add_pos ((hmem _).1 hα).2 ((hmem _).1 hβ).2⟩

/-- A nondegenerate limit modulo the split component supplies the data of part (a″) on the
intersection of the given elliptic Cartan with `⁰𝔤`. -/
theorem limitOfDiscreteSeriesCartanData (R : RealReductiveGroup 𝔸 G) :
    LimitOfDiscreteSeriesCartanDataStatement.{u, v, w} R := by
  intro hconn hR R₀ 𝔥 h𝔥 P hP hc δ χ hδ
  let : ConnectedSpace R.zeroGroup := hc
  let S := R₀.identityComponent
  let 𝔱₀ := 𝔥.comap (R.zeroLieInclusion hR)
  have hL : R₀.lieAlgebra = S.lieAlgebra := R₀.identityComponent_lieAlgebra.symm
  let 𝔱 : LieSubalgebra ℝ S.lieAlgebra := cartanTransport hL 𝔱₀
  let e : 𝔱 ≃ₗ[ℝ] 𝔱₀ := cartanTransportEquiv hL 𝔱₀
  have he (X : 𝔱) : ((e X : R₀.lieAlgebra) : 𝔸) = ((X : S.lieAlgebra) : 𝔸) :=
    coe_cartanTransportEquiv hL 𝔱₀ X
  have ht₀ := isCompactCartan_comap hR h𝔥
  have ht : S.IsCompactCartan 𝔱 := by
    refine ⟨isCartanSubalgebra_transport hL ht₀.1, ?_⟩
    intro X hX
    have hK := R₀.mem_realKAlgebra.mp (ht₀.2 (e ⟨X, hX⟩).property)
    apply S.mem_realKAlgebra.mpr
    change R₀.dagger (X : 𝔸) = -(X : 𝔸)
    simpa only [he] using hK
  have hS : S.IsInnerType := Bridge.isInnerType_identityComponent R₀ (R.zeroReductive_isInnerType hR)
  obtain ⟨𝔟, lam, Δ, hlimit⟩ := exists_limitOfDiscreteSeries_of_connected R₀ hδ.2.2
  obtain ⟨k, hk⟩ := S.exists_conjSubalgebra_eq_of_isCompactCartan hlimit.1 ht
  have hlimit' := S.isLimitOfDiscreteSeries_cartanConj hS k hk ht hlimit
  let j₀ := R.comapZeroLieInclusion hR 𝔥
  let j : 𝔱 →ₗ[ℝ] 𝔥 := j₀.toLinearMap ∘ₗ e.toLinearMap
  have hj (X : 𝔱) : (((j X : 𝔥) : R.lieAlgebra) : 𝔸) = ((X : S.lieAlgebra) : 𝔸) :=
    (R.coe_comapZeroLieInclusion hR 𝔥 (e X)).trans (he X)
  refine ⟨𝔱, S.cartanConjForms hk lam, S.cartanConjForms hk '' Δ, hlimit',
    fun X => ⟨j X, (hj X).symm⟩, ?_⟩
  have hC : R.IsCartanSubalgebra 𝔥 := h𝔥.1.1
  have hroot_iff (α' : 𝔱 →ₗ[ℝ] ℂ) :
      S.IsRoot 𝔱 α' ↔ R₀.IsRoot 𝔱₀ (α' ∘ₗ e.symm.toLinearMap) := by
    simp only [IsRoot, Submodule.ne_bot_iff, mem_rootSpace]
    exact rootCriterion_transport hL 𝔱₀ α'
  have hrestrict (α : 𝔥 →ₗ[ℝ] ℂ) (hα : R.IsCartanRoot 𝔥 α) :
      S.IsRoot 𝔱 (α ∘ₗ j) := by
    apply (hroot_iff _).2
    have heq : (α ∘ₗ j) ∘ₗ e.symm.toLinearMap = α ∘ₗ j₀.toLinearMap :=
      LinearMap.ext fun X => by
        change α (j₀ (e (e.symm X))) = α (j₀ X)
        rw [e.apply_symm_apply]
    rw [heq]
    exact isRoot_comp_comapZeroLieInclusion hR hC hα
  let q : 𝔥 →ₗ[ℝ] 𝔱 := e.symm.toLinearMap ∘ₗ R.comapZeroProjection hR hC
  have hqj (X : 𝔱) : q (j X) = X := by
    change e.symm (R.comapZeroProjection hR hC (j₀ (e X))) = X
    rw [comapZeroProjection_comapZeroLieInclusion, e.symm_apply_apply]
  have hextend (α' : 𝔱 →ₗ[ℝ] ℂ) (hα' : S.IsRoot 𝔱 α') :
      R.IsCartanRoot 𝔥 (α' ∘ₗ q) := by
    rw [← LinearMap.comp_assoc]
    exact isCartanRoot_comp_comapZeroProjection hR hC ((hroot_iff _).1 hα')
  obtain ⟨X₀, hreg, hΔ⟩ := hlimit'.2.2.1
  have hY₀ (α : 𝔥 →ₗ[ℝ] ℂ) (hα : R.IsCartanRoot 𝔥 α) : (α (j X₀)).im ≠ 0 := by
    have hroot := hrestrict α hα
    have hre := (compactCartanRootNegation S 𝔱 ht (α ∘ₗ j) hroot).1 X₀
    intro him
    exact hreg _ hroot (Complex.ext (by simpa only [Complex.zero_re] using hre)
      (by simpa only [Complex.zero_im, LinearMap.comp_apply] using him))
  obtain ⟨P₀, hP₀, hmem⟩ := exists_isCartanPositiveSystem_of_im_ne_zero hP (j X₀) hY₀
  refine ⟨P₀, hP₀, fun α' => ?_⟩
  rw [hΔ]
  change (S.IsRoot 𝔱 α' ∧ 0 < (α' X₀).im) ↔
    ∃ α ∈ P₀, ∀ (X : 𝔱) (Y : 𝔥),
      ((X : S.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) → α' X = α Y
  constructor
  · rintro ⟨hroot, hpos⟩
    refine ⟨α' ∘ₗ q, (hmem _).2 ⟨hextend α' hroot, ?_⟩, ?_⟩
    · rwa [LinearMap.comp_apply, hqj]
    · intro X Y hXY
      have hY : Y = j X := Subtype.ext (Subtype.ext (hXY.symm.trans (hj X).symm))
      rw [hY, LinearMap.comp_apply, hqj]
  · rintro ⟨α, hα, hrel⟩
    obtain ⟨hroot, hpos⟩ := (hmem _).1 hα
    have heq : α' = α ∘ₗ j := LinearMap.ext fun X => hrel X (j X) (hj X).symm
    rw [heq]
    exact ⟨hrestrict α hroot, hpos⟩

end Langlands.RealReductive
