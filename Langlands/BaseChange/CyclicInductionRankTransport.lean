import Langlands.BaseChange.CyclicInductionNormalization

/-! # The common centralizer in the prescribed spherical ranks -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.GeneralLinear Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem reindex_finCongr_refl (K : Type*) [CommRing K] (n : ℕ) :
    GeneralLinear.reindex (R := K) (finCongr (rfl : n = n)) = MulEquiv.refl _ := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  apply Matrix.ext
  intro i j
  rfl

section Algebra

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  {d m n : ℕ} (b : Module.Basis (Fin d) F E)

/-- The restriction embedding read in the prescribed target rank. -/
def restrictionEmbeddingAtRank (h : n = m * d) : GeneralLinear m E →* GeneralLinear n F :=
  (GeneralLinear.reindex (R := F) (finCongr h)).symm.toMonoidHom.comp (restrictionEmbedding b m)

@[simp] theorem restrictionEmbeddingAtRank_refl :
    restrictionEmbeddingAtRank b (rfl : m * d = m * d) = restrictionEmbedding b m := by
  unfold restrictionEmbeddingAtRank
  rw [reindex_finCongr_refl]
  rfl

theorem isRegularSemisimple_restrictionEmbeddingAtRank (h : n = m * d) (γ : GeneralLinear m E) :
    IsRegularSemisimple (restrictionEmbeddingAtRank b h γ) ↔
      IsRegularSemisimple (restrictionEmbedding b m γ) := by
  subst n
  rw [restrictionEmbeddingAtRank_refl]

theorem kappa_det_eq_one_of_mem_centralizer_restrictionEmbeddingAtRank
    [FiniteDimensional F E] (h : n = m * d)
    (κ : Fˣ →* Circle) (hκ : κ.ker = LocalClassField.normSubgroup F E) (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) :
    ∀ c ∈ glCentralizer (restrictionEmbeddingAtRank b h γ),
      (κ.comp GeneralLinear.determinant) c = 1 := by
  subst n
  rw [restrictionEmbeddingAtRank_refl]
  exact fun _ hc => kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding b κ hκ γ hγ hc

end Algebra

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier]
  {d m n : ℕ} (b : Module.Basis (Fin d) F.Carrier E.Carrier)

section Centralizer

variable [IsScalarTower (Padic p) F.Carrier E.Carrier] [FiniteDimensional F.Carrier E.Carrier]

/-- The centralizer isomorphism for the reindexed restriction. -/
def restrictionCentralizerAtRankContinuousMulEquiv (h : n = m * d)
    (γ : GeneralLinear m E.Carrier) (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) :
    glCentralizer γ ≃ₜ* glCentralizer (restrictionEmbeddingAtRank b h γ) := by
  subst n
  rw [restrictionEmbeddingAtRank_refl]
  exact restrictionCentralizerContinuousMulEquiv F E b γ hγ

@[simp] theorem restrictionCentralizerAtRankContinuousMulEquiv_val (h : n = m * d)
    (γ : GeneralLinear m E.Carrier) (hγ : IsRegularSemisimple (restrictionEmbedding b m γ))
    (t : glCentralizer γ) :
    (restrictionCentralizerAtRankContinuousMulEquiv F E b h γ hγ t).val =
      restrictionEmbeddingAtRank b h t.val := by
  subst n
  simp only [restrictionCentralizerAtRankContinuousMulEquiv, restrictionEmbeddingAtRank_refl]
  rfl

end Centralizer

/-- The matching identity in the given target coordinates, with the same
compatibility and common-centralizer conditions on Haar measures. -/
def KappaMatchAtRank (h : n = m * d) (κ : F.Carrierˣ →* Circle)
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (e : E.Carrier)
    (μG : Measure (GeneralLinear n F.Carrier)) (μH : Measure (GeneralLinear m E.Carrier))
    (φ : GeneralLinear n F.Carrier → ℂ) (f : GeneralLinear m E.Carrier → ℂ)
    (γ : GeneralLinear m E.Carrier) : Prop :=
  let ρ := restrictionEmbeddingAtRank b h
  let g := ρ γ
  ∀ (μTH : Measure (glCentralizer γ)) [μTH.IsHaarMeasure] [μTH.IsMulRightInvariant]
    (μTG : Measure (glCentralizer g)) [μTG.IsHaarMeasure] [μTG.IsMulRightInvariant]
    (νH : Measure (LeftQuotient (glCentralizer γ)))
    (νG : Measure (LeftQuotient (glCentralizer g))),
    IsCompatible _ μH μTH νH → IsCompatible _ μG μTG νG →
    Measure.map (fun t : glCentralizer γ => ρ t.val) μTH =
      Measure.map (fun t : glCentralizer g => t.val) μTG →
    inductionTransferFactor b κ σ e γ * kappaOrbitalIntegral κ g νG φ = orbitalIntegral γ νH f

/-- The given-rank matching relation is the matching relation with the spherical
Haar measure pushed forward and the test pulled through the inverse reindexing. -/
theorem kappaMatchAtRank_iff (h : n = m * d) (κ : F.Carrierˣ →* Circle)
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (e : E.Carrier)
    (μG : Measure (GeneralLinear n F.Carrier)) (μH : Measure (GeneralLinear m E.Carrier))
    (φ : GeneralLinear n F.Carrier → ℂ) (f : GeneralLinear m E.Carrier → ℂ)
    (γ : GeneralLinear m E.Carrier) :
    KappaMatchAtRank F E b h κ σ e μG μH φ f γ ↔
      KappaMatchAt b κ σ e (Measure.map (GeneralLinear.reindex (R := F.Carrier) (finCongr h)) μG) μH
        (φ ∘ (GeneralLinear.reindex (R := F.Carrier) (finCongr h)).symm) f γ := by
  subst n
  rw [reindex_finCongr_refl]
  change KappaMatchAtRank F E b rfl κ σ e μG μH φ f γ ↔
    KappaMatchAt b κ σ e (Measure.map id μG) μH (φ ∘ id) f γ
  simp only [Measure.map_id, Function.comp_id, KappaMatchAtRank, restrictionEmbeddingAtRank_refl,
    KappaMatchAt]
  rfl

end Langlands.BaseChange
