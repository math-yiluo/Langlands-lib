import Langlands.Representation.RealReductive.InductionRepresentation

/-! # Equivalence of normalized inductions with equivalent coefficients -/

open MeasureTheory

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v, w'} P.zeroLeviSubgroup}
  (ν : P.ComplexDual)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

private def smoothInductionMap (e : σ.Space →L[ℂ] τ.Space)
    (he : ∀ m x, e (σ.action m x) = τ.action m (e x)) :
    P.normalizedInductionSmooth σ ν →ₗ[ℂ] P.normalizedInductionSmooth τ ν where
  toFun F := ⟨fun g => e (F.1 g), by
    obtain ⟨⟨D, hD0, hDc, hDd⟩, hcov⟩ := F.2
    refine ⟨⟨fun l g => e (D l g), funext fun g => congrArg e (congrFun hD0 g),
      fun l => e.continuous.comp (hDc l), fun i l g => ?_⟩, fun g m X n => ?_⟩
    · exact (e.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hDd i l g)
    · change e (F.1 (g * m * P.coverA (MonoidHom.id G) X * n)) =
        Complex.exp (-(ν X + (P.rho X : ℂ))) • τ.action (P.coverMIdHom m⁻¹) (e (F.1 g))
      rw [hcov, map_smul]
      exact congrArg (Complex.exp (-(ν X + (P.rho X : ℂ))) • ·) (he _ _)⟩
  map_add' F F' := Subtype.ext (funext fun g => e.map_add (F.1 g) (F'.1 g))
  map_smul' c F := Subtype.ext (funext fun g => e.map_smul c (F.1 g))

private theorem compLpL_restrict (e : σ.Space →L[ℂ] τ.Space)
    (he : ∀ m x, e (σ.action m x) = τ.action m (e x))
    (F : P.normalizedInductionSmooth σ ν) :
    e.compLpL 2 R.maximalCompactHaar (P.normalizedInductionRestrict σ ν F) =
      P.normalizedInductionRestrict τ ν (smoothInductionMap P ν e he F) := by
  apply Lp.ext
  filter_upwards [e.coeFn_compLpL (P.normalizedInductionRestrict σ ν F),
    P.coeFn_normalizedInductionRestrict σ ν F,
    P.coeFn_normalizedInductionRestrict τ ν (smoothInductionMap P ν e he F)]
    with k hmap hF hT
  exact hmap.trans ((congrArg e hF).trans hT.symm)

private def inductionMap (e : σ.Space →L[ℂ] τ.Space)
    (he : ∀ m x, e (σ.action m x) = τ.action m (e x)) :
    P.normalizedInductionSpace σ ν →L[ℂ] P.normalizedInductionSpace τ ν :=
  let L := e.compLpL 2 R.maximalCompactHaar
  (L.comp (P.normalizedInductionSpace σ ν).subtypeL).codRestrict
    (P.normalizedInductionSpace τ ν) (fun f => by
      change (f : Lp σ.Space 2 R.maximalCompactHaar) ∈
        L ⁻¹' (P.normalizedInductionSpace τ ν : Set (Lp τ.Space 2 R.maximalCompactHaar))
      apply closure_minimal ?_ ((Submodule.isClosed_topologicalClosure
        (LinearMap.range (P.normalizedInductionRestrict τ ν))).preimage L.continuous) f.2
      rintro _ ⟨F, rfl⟩
      change L (P.normalizedInductionRestrict σ ν F) ∈ P.normalizedInductionSpace τ ν
      rw [compLpL_restrict P ν e he]
      exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩)

private theorem inductionMap_embed (e : σ.Space →L[ℂ] τ.Space)
    (he : ∀ m x, e (σ.action m x) = τ.action m (e x))
    (F : P.normalizedInductionSmooth σ ν) :
    inductionMap P ν e he (P.normalizedInductionEmbed σ ν F) =
      P.normalizedInductionEmbed τ ν (smoothInductionMap P ν e he F) :=
  Subtype.ext (compLpL_restrict P ν e he F)

private theorem inductionMap_leftInverse (e : σ.Space ≃L[ℂ] τ.Space)
    (he : ∀ m x, e.toContinuousLinearMap (σ.action m x) = τ.action m (e.toContinuousLinearMap x))
    (hes : ∀ m x, e.symm.toContinuousLinearMap (τ.action m x) =
      σ.action m (e.symm.toContinuousLinearMap x)) :
    Function.LeftInverse (inductionMap P ν e.symm.toContinuousLinearMap hes)
      (inductionMap P ν e.toContinuousLinearMap he) := by
  let forward := inductionMap P ν e.toContinuousLinearMap he
  let backward := inductionMap P ν e.symm.toContinuousLinearMap hes
  intro f
  refine congrFun ((P.denseRange_normalizedInductionEmbed σ ν).equalizer
    (g := backward ∘ forward) (h := id) (backward.continuous.comp forward.continuous)
    continuous_id (funext fun F => ?_)) f
  change backward (forward (P.normalizedInductionEmbed σ ν F)) =
    P.normalizedInductionEmbed σ ν F
  dsimp only [forward, backward]
  rw [inductionMap_embed, inductionMap_embed]
  exact congrArg (P.normalizedInductionEmbed σ ν)
    (Subtype.ext (funext fun g => e.symm_apply_apply (F.1 g)))

/-- Equivalent coefficient representations with the same exponent give continuously
equivalent normalized induced representations. -/
theorem exists_normalizedInduction_equiv (h : σ.IsEquivalent τ) :
    ∃ E : P.normalizedInductionSpace σ ν ≃L[ℂ] P.normalizedInductionSpace τ ν,
      ∀ g f, E (P.normalizedInductionRep σ ν g f) = P.normalizedInductionRep τ ν g (E f) := by
  obtain ⟨e, he⟩ := h
  have hes : ∀ m x, e.symm (τ.action m x) = σ.action m (e.symm x) := by
    intro m x
    apply e.injective
    simpa only [e.apply_symm_apply] using (he m (e.symm x)).symm
  change ∀ m x, e.toContinuousLinearMap (σ.action m x) = τ.action m (e.toContinuousLinearMap x) at he
  change ∀ m x, e.symm.toContinuousLinearMap (τ.action m x) =
    σ.action m (e.symm.toContinuousLinearMap x) at hes
  let forward := inductionMap P ν e.toContinuousLinearMap he
  let backward := inductionMap P ν e.symm.toContinuousLinearMap hes
  let E : P.normalizedInductionSpace σ ν ≃L[ℂ] P.normalizedInductionSpace τ ν :=
    { toLinearEquiv :=
        { forward.toLinearMap with
          invFun := backward
          left_inv := inductionMap_leftInverse P ν e he hes
          right_inv := inductionMap_leftInverse P ν e.symm hes he }
      continuous_toFun := forward.continuous
      continuous_invFun := backward.continuous }
  refine ⟨E, fun g f => ?_⟩
  change forward (P.normalizedInductionRep σ ν g f) =
    P.normalizedInductionRep τ ν g (forward f)
  refine congrFun ((P.denseRange_normalizedInductionEmbed σ ν).equalizer
    (g := forward ∘ P.normalizedInductionRep σ ν g)
    (h := P.normalizedInductionRep τ ν g ∘ forward)
    (forward.continuous.comp (P.normalizedInductionRep σ ν g).continuous)
    ((P.normalizedInductionRep τ ν g).continuous.comp forward.continuous)
    (funext fun F => ?_)) f
  change forward (P.normalizedInductionRep σ ν g (P.normalizedInductionEmbed σ ν F)) =
    P.normalizedInductionRep τ ν g (forward (P.normalizedInductionEmbed σ ν F))
  dsimp only [forward]
  rw [normalizedInductionRep_embed, inductionMap_embed, inductionMap_embed,
    normalizedInductionRep_embed]
  rfl

end Langlands.RealReductive.ParabolicPair
