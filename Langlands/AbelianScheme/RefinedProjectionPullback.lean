import Langlands.AbelianScheme.ArtinianDeRhamChartChoice
import Langlands.AlgebraicGeometry.AffineCechDeRhamActualComposition

/-! # Corrected pullback of refined projection pullbacks of abelian schemes -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (I : Ideal R) (hI : I * I = ⊥)
  {B B' : AbelianScheme (Spec (CommRingCat.of R))} {Q Q' : Scheme.{u}}
  {πQ : Q ⟶ Spec (CommRingCat.of R)} {πQ' : Q' ⟶ Spec (CommRingCat.of R)}
  [Smooth πQ] [IsSeparated πQ] [Smooth πQ'] [IsSeparated πQ']
  (p : Q ⟶ B.X.left) (hp : p ≫ B.X.hom = πQ)
  (p' : Q' ⟶ B'.X.left) (hp' : p' ≫ B'.X.hom = πQ')
  (p₀ : quotientReduction πQ I ⟶ quotientReduction B.X.hom I)
  (hp₀ : p₀ ≫ pullback.snd B.X.hom (quotientBaseMap I) = pullback.snd πQ (quotientBaseMap I))
  (hp₀φ : p₀ ≫ quotientReductionMap B.X.hom I = quotientReductionMap πQ I ≫ p)
  (p₀' : quotientReduction πQ' I ⟶ quotientReduction B'.X.hom I)
  (hp₀' : p₀' ≫ pullback.snd B'.X.hom (quotientBaseMap I) =
    pullback.snd πQ' (quotientBaseMap I))
  (hp₀φ' : p₀' ≫ quotientReductionMap B'.X.hom I = quotientReductionMap πQ' I ≫ p')
  (nB : quotientReduction B'.X.hom I ⟶ quotientReduction B.X.hom I)
  (hnB : nB ≫ pullback.snd B.X.hom (quotientBaseMap I) = pullback.snd B'.X.hom (quotientBaseMap I))
  (nQ : quotientReduction πQ' I ⟶ quotientReduction πQ I)
  (hnQ : nQ ≫ pullback.snd πQ (quotientBaseMap I) = pullback.snd πQ' (quotientBaseMap I))
  (hcomm : nQ ≫ p₀ = p₀' ≫ nB)
  (UB : Scheme.AffineOpenCover.{u} B.X.left) (UB' : Scheme.AffineOpenCover.{u} B'.X.left)
  (W : Scheme.AffineOpenCover.{u} Q) (W' : Scheme.AffineOpenCover.{u} Q')
  [Finite UB.I₀] [Finite UB'.I₀] [Finite W.I₀] [Finite W'.I₀]
  (c : W.I₀ → UB.I₀) (hc : ∀ i, coverOpens W i ≤ p ⁻¹ᵁ coverOpens UB (c i))
  (c' : W'.I₀ → UB'.I₀) (hc' : ∀ i, coverOpens W' i ≤ p' ⁻¹ᵁ coverOpens UB' (c' i))
  (αB : UB'.I₀ → UB.I₀)
  (hαB : ∀ i, quotientReductionMap B'.X.hom I ⁻¹ᵁ coverOpens UB' i ≤
    (nB ≫ quotientReductionMap B.X.hom I) ⁻¹ᵁ coverOpens UB (αB i))
  (V₁ : Scheme.AffineOpenCover.{u} Q) [Finite V₁.I₀]
  (ρ : V₁.I₀ → W.I₀) (hρ : ∀ k, coverOpens V₁ k ≤ coverOpens W (ρ k))
  (V₁' : Scheme.AffineOpenCover.{u} Q') [Finite V₁'.I₀]
  (ρ' : V₁'.I₀ → W'.I₀) (hρ' : ∀ k, coverOpens V₁' k ≤ coverOpens W' (ρ' k))
  (γ : V₁'.I₀ → V₁.I₀)
  (hγ : ∀ k, quotientReductionMap πQ' I ⁻¹ᵁ coverOpens V₁' k ≤
    (nQ ≫ quotientReductionMap πQ I) ⁻¹ᵁ coverOpens V₁ (γ k))

omit [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R] [Finite UB.I₀] [Finite UB'.I₀]
  [Finite W.I₀] [Finite W'.I₀] [Finite V₁.I₀] [Finite V₁'.I₀] in
private lemma reduced_le_of_le {X Y : Scheme.{u}} {fX : X ⟶ Spec (CommRingCat.of R)}
    {fY : Y ⟶ Spec (CommRingCat.of R)}
    {SX : Scheme.AffineOpenCover.{u} X} {SY : Scheme.AffineOpenCover.{u} Y}
    (φ : X ⟶ Y) (n : quotientReduction fX I ⟶ quotientReduction fY I)
    (hnφ : n ≫ quotientReductionMap fY I = quotientReductionMap fX I ≫ φ)
    (a : SX.I₀ → SY.I₀) (ha : ∀ i, coverOpens SX i ≤ φ ⁻¹ᵁ coverOpens SY (a i)) (i : SX.I₀) :
    quotientReductionMap fX I ⁻¹ᵁ coverOpens SX i ≤
      (n ≫ quotientReductionMap fY I) ⁻¹ᵁ coverOpens SY (a i) := by
  rw [hnφ]
  exact fun x hx => ha i hx

include hp₀ hp₀' hp₀φ hp₀φ' hcomm in
/-- Pulling back along a projection, refining, and then taking a corrected
pullback of the products agrees with first taking the corrected pullback on
the factors, then the projection pullback and refinement on the source. -/
theorem refinedProjectionPullback_reduced :
    ((schemePullbackH1 (𝟙 Q') (Category.id_comp _) ρ' hρ').comp
        (schemePullbackH1 p' hp' c' hc')).comp
      (reducedSchemePullbackH1 (U := UB') (V := UB) I hI nB hnB αB hαB) =
    (reducedSchemePullbackH1 (U := V₁') (V := V₁) I hI nQ hnQ γ hγ).comp
      ((schemePullbackH1 (𝟙 Q) (Category.id_comp _) ρ hρ).comp
        (schemePullbackH1 p hp c hc)) := by
  rw [← reducedSchemePullbackH1_eq_schemePullbackH1 I hI (𝟙 Q') (Category.id_comp _) ρ' hρ'
      (𝟙 _) (Category.id_comp _) (by rw [Category.id_comp, Category.comp_id])
      (reduced_le_of_le I (𝟙 Q') (𝟙 _) (by rw [Category.id_comp, Category.comp_id])
        ρ' (fun k => hρ' k)),
    ← reducedSchemePullbackH1_eq_schemePullbackH1 I hI p' hp' c' hc' p₀' hp₀' hp₀φ'
      (reduced_le_of_le I p' p₀' hp₀φ' c' hc'),
    ← reducedSchemePullbackH1_eq_schemePullbackH1 I hI (𝟙 Q) (Category.id_comp _) ρ hρ
      (𝟙 _) (Category.id_comp _) (by rw [Category.id_comp, Category.comp_id])
      (reduced_le_of_le I (𝟙 Q) (𝟙 _) (by rw [Category.id_comp, Category.comp_id])
        ρ (fun k => hρ k)),
    ← reducedSchemePullbackH1_eq_schemePullbackH1 I hI p hp c hc p₀ hp₀ hp₀φ
      (reduced_le_of_le I p p₀ hp₀φ c hc),
    ← reducedSchemePullbackH1_comp, ← reducedSchemePullbackH1_comp,
    ← reducedSchemePullbackH1_comp, ← reducedSchemePullbackH1_comp]
  have hm : (𝟙 _ ≫ p₀') ≫ nB = nQ ≫ 𝟙 _ ≫ p₀ := by
    rw [Category.id_comp, Category.id_comp, hcomm]
  have hch : ∀ i, quotientReductionMap πQ' I ⁻¹ᵁ coverOpens V₁' i ≤
      ((nQ ≫ 𝟙 _ ≫ p₀) ≫ quotientReductionMap B.X.hom I) ⁻¹ᵁ coverOpens UB ((αB ∘ c' ∘ ρ') i) := by
    intro i x hx
    rw [← hm]
    have h₁ : quotientReductionMap B'.X.hom I (p₀' x) ∈ coverOpens UB' (c' (ρ' i)) := by
      have e : quotientReductionMap B'.X.hom I (p₀' x) = p' (quotientReductionMap πQ' I x) := by
        rw [← Scheme.Hom.comp_apply, hp₀φ', Scheme.Hom.comp_apply]
      rw [e]
      exact hc' (ρ' i) (hρ' i hx)
    change (((𝟙 _ ≫ p₀') ≫ nB) ≫ quotientReductionMap B.X.hom I) x ∈
      coverOpens UB ((αB ∘ c' ∘ ρ') i)
    rw [Category.id_comp, Category.assoc, Scheme.Hom.comp_apply]
    exact hαB (c' (ρ' i)) h₁
  rw [reducedSchemePullbackH1_congr I hI _ _ _ (by
    rw [Category.assoc, Category.assoc, Category.id_comp, hp₀, hnQ]) hm _ _ hch]
  exact reducedPullbackH1_eq_of_chartChoice (B := B) (V := UB) (I := I) (hI := hI) (f := πQ')
    (S := V₁') (m := nQ ≫ 𝟙 _ ≫ p₀) _ _ _ _ _

end Langlands.AbelianScheme
