import Langlands.Covering.KazhdanPatterson.KPLeviCoverExistence
import Langlands.Analysis.FiniteProductL2SliceSeparation
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Equivariant block maps from pairings with products of square-integrable functions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Filter
open scoped _root_.InnerProductSpace

variable {I : Type} [Fintype I] {X : I → Type} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]

/-- Componentwise pullback on the product of the block quotients. -/
def blockL2Transport {t : ∀ i, X i → X i} (ht : ∀ i, MeasurePreserving (t i) (μ i) (μ i)) :
    Lp ℂ 2 (Measure.pi μ) →ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi μ) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_pi μ μ ht)

theorem blockL2Transport_product {t : ∀ i, X i → X i}
    (ht : ∀ i, MeasurePreserving (t i) (μ i) (μ i)) (v : ∀ i, Lp ℂ 2 (μ i)) :
    blockL2Transport ht (l2SeparatedProduct μ v) =
      l2SeparatedProduct μ (fun i => Lp.compMeasurePreserving _ (ht i) (v i)) := by
  apply Lp.ext
  have hp := measurePreserving_pi μ μ ht
  have hc := ae_all_iff.mpr (fun i => (Measure.quasiMeasurePreserving_eval μ i).ae_eq_comp
    (Lp.coeFn_compMeasurePreserving (v i) (ht i)))
  filter_upwards [Lp.coeFn_compMeasurePreserving (l2SeparatedProduct μ v) hp,
    hp.quasiMeasurePreserving.ae_eq_comp (coeFn_l2SeparatedProduct μ v),
    coeFn_l2SeparatedProduct μ (fun i => Lp.compMeasurePreserving _ (ht i) (v i)), hc]
    with x ha hb hd he
  exact (ha.trans hb).trans ((Finset.prod_congr rfl fun i _ => (he i).symm).trans hd.symm)

variable {R M P : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [Group M] [Group P] {σ : Representation ℂ M R} {Z : Submodule ℂ R} [CompleteSpace Z]

private theorem adjoint_intertwines {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] (J : Z →L[ℂ] Y) (A : Y →ₗᵢ[ℂ] Y) (g : M)
    (hu : ∀ x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hZ : ∀ h x, x ∈ Z → σ h x ∈ Z)
    (he : ∀ z : Z, J ⟨σ g z, hZ g _ z.property⟩ = A (J z)) (v : Y) :
    (J.adjoint (A v) : R) = σ g (J.adjoint v) := by
  suffices J.adjoint (A v) = (⟨σ g (J.adjoint v), hZ g _ (J.adjoint v).property⟩ : Z) from
    congrArg Subtype.val this
  apply ext_inner_left ℂ
  intro z
  let w : Z := ⟨σ g⁻¹ z, hZ _ _ z.property⟩
  have hz : z = (⟨σ g w, hZ _ _ w.property⟩ : Z) :=
    Subtype.ext (σ.self_inv_apply g z).symm
  rw [hz, ContinuousLinearMap.adjoint_inner_right, he, A.inner_map_map,
    ← ContinuousLinearMap.adjoint_inner_right]
  exact (hu w (J.adjoint v)).symm

/-- An equivariant continuous linear map into the product space, detected by
one separated test on the specified summands, suffices for a block map. -/
theorem HasEquivariantBlockMap.of_l2Pairing {G : I → Type} [∀ i, Group (G i)]
    {ρ : ∀ i, Representation ℂ (G i) (Lp ℂ 2 (μ i))} {W : ∀ i, Submodule ℂ (Lp ℂ 2 (μ i))}
    {α : P →* M} {β : P →* ∀ i, G i} {t : P → ∀ i, X i → X i}
    (ht : ∀ p i, MeasurePreserving (t p i) (μ i) (μ i))
    (hρ : ∀ p i v, ρ i (β p i) v = Lp.compMeasurePreserving _ (ht p i) v)
    (hu : ∀ p x y, ⟪σ (α p) x, σ (α p) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hZ : ∀ g x, x ∈ Z → σ g x ∈ Z) (J : Z →L[ℂ] Lp ℂ 2 (Measure.pi μ))
    (he : ∀ p (z : Z), J ⟨σ (α p) z, hZ _ _ z.property⟩ = blockL2Transport (ht p) (J z))
    (hpair : ∃ (z : Z) (v : ∀ i, Lp ℂ 2 (μ i)), (∀ i, v i ∈ W i) ∧ ⟪J z, l2SeparatedProduct μ v⟫_ℂ ≠ 0) :
    HasEquivariantBlockMap ρ W σ Z α β := by
  let T := (Z.subtypeL ∘L J.adjoint).compContinuousMultilinearMap (l2SeparatedProduct μ)
  refine ⟨T, ?_, fun v _ => ⟨(J.adjoint (l2SeparatedProduct μ v)).property, fun p => ?_⟩⟩
  · obtain ⟨z,v,hv,hne⟩ := hpair
    refine ⟨v,hv,fun h => hne ?_⟩
    have h0 : J.adjoint (l2SeparatedProduct μ v) = 0 := Subtype.ext h
    rw [← ContinuousLinearMap.adjoint_inner_right, h0, inner_zero_right]
  · simp only [hρ]
    change (J.adjoint (l2SeparatedProduct μ _) : R) = σ (α p) (J.adjoint (l2SeparatedProduct μ v))
    rw [← blockL2Transport_product]
    exact adjoint_intertwines J _ _ (hu p) hZ (he p) _

end Langlands.KazhdanPatterson
