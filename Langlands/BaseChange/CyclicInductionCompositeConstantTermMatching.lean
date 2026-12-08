import Langlands.BaseChange.CyclicInductionCompositeOrbitalDescent
import Langlands.BaseChange.NonarchimedeanParabolicOrbitalDescent
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight
import Langlands.BaseChange.TwistedLocalDescent.LocalHelpers
import Langlands.BaseChange.AlgebraRestrictionBaseChange

/-! # Constant terms as matching tests at composite places -/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands QuotientIntegration TraceFormula HarmonicAnalysis TwistedVanDijk

universe u v w

attribute [local instance] LocalFieldTopology.t2Space
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Restriction

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E' : Type w} [Field E'] [TopologicalSpace E'] [IsTopologicalRing E'] [Algebra F E']
  [IsModuleTopology F E'] {q : ℕ} (b' : Module.Basis (Fin q) F E') (n : ℕ)

/-- When `E'` carries the module topology over `F`, the restriction of scalars
`M_n(E') → M_{nq}(F)` along a basis `b'` is continuous. -/
theorem continuous_algebraRestrictionMatrix_of_isModuleTopology :
    Continuous (algebraRestrictionMatrixAlgHom b' n :
      Matrix (Fin n) (Fin n) E' → Matrix (Fin (n * q)) (Fin (n * q)) F) := by
  refine continuous_pi fun p => continuous_pi fun r => ?_
  obtain ⟨⟨a, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨c, k'⟩, rfl⟩ := finProdFinEquiv.surjective r
  simp only [algebraRestrictionMatrixAlgHom_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have hcoord : Continuous (b'.coord k) :=
    IsModuleTopology.continuous_of_linearMap _
  have hentry : Continuous fun X : Matrix (Fin n) (Fin n) E' => X a c * b' k' :=
    (((continuous_apply c).comp (continuous_apply a)) :
      Continuous fun X : Matrix (Fin n) (Fin n) E' => X a c).mul continuous_const
  exact hcoord.comp hentry

/-- When `E'` carries the module topology over `F`, the restriction embedding
`GL_n(E') → GL_{nq}(F)` along a basis `b'` is continuous. -/
theorem continuous_algebraRestrictionEmbedding_of_isModuleTopology :
    Continuous (algebraRestrictionEmbedding b' n) := by
  rw [Units.continuous_iff]
  constructor
  · exact (continuous_algebraRestrictionMatrix_of_isModuleTopology b' n).comp
      Units.continuous_val
  · change Continuous fun X : GeneralLinear n E' =>
      ((algebraRestrictionEmbedding b' n X⁻¹ : GeneralLinear (n * q) F) :
        Matrix (Fin (n * q)) (Fin (n * q)) F)
    exact (continuous_algebraRestrictionMatrix_of_isModuleTopology b' n).comp
      Units.continuous_coe_inv

end Restriction

section Composite

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra F E]
  {E' : Type w} [Field E'] [ValuativeRel E'] [TopologicalSpace E']
  [IsNonarchimedeanLocalField E'] [Algebra F E'] [IsModuleTopology F E'] [FiniteDimensional F E']
  {m p q : ℕ} (hm : 0 < m)

local notation "B" => cyclicInductionSplitBlockShape m (p + 1) hm

set_option maxHeartbeats 1600000 in
/-- Composite constant-term matching. In the setting of `areWeightedTransferMatching_composite`
over nonarchimedean local fields, with the residue-normalized absolute value of `F`, the Haar
measure on `GL_{m(p+1)}(E')` giving its integral points volume one, and the measure on `GL_m(E)`
carried to the normalized Levi measure: if `φ'` matches the Schwartz–Bruhat test `f'` over `E'`,
then `φ` matches the normalized constant term of `f'` composed with the block coordinates. -/
theorem areWeightedTransferMatching_compositeConstantTerm
    [MeasurableSpace (GeneralLinear (m * ((p + 1) * q)) F)]
    [BorelSpace (GeneralLinear (m * ((p + 1) * q)) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    [MeasurableSpace (GeneralLinear (m * (p + 1) * q) F)]
    [BorelSpace (GeneralLinear (m * (p + 1) * q) F)]
    [MeasurableSpace (GeneralLinear (m * (p + 1)) E')]
    [BorelSpace (GeneralLinear (m * (p + 1)) E')]
    [MeasurableSpace ((B).Levi E')] [BorelSpace ((B).Levi E')]
    {σ : E ≃ₐ[F] E} {τ : E' ≃ₐ[F] E'} (hσ : IsCyclicAlgebra σ ((p + 1) * q))
    (hτ : IsCyclicAlgebra τ q) (c : E ≃ₐ[F] (Fin (p + 1) → E')) (hc : Continuous c)
    (hi : Continuous c.symm)
    (hshift : ∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ)
    (hwrap : ∀ x : E, c (σ x) (Fin.last p) = τ (c x 0))
    (b : Module.Basis (Fin ((p + 1) * q)) F E) (b' : Module.Basis (Fin q) F E')
    (κ : Fˣ →* Circle) (hκ : ∀ a : Fˣ, (∃ y : E', Algebra.norm F y = a) → κ a = 1)
    (e₀ : E) (hEig : σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀)
    (x : GeneralLinear (m * ((p + 1) * q)) F)
    (hx : ∀ γ : GeneralLinear m E, algebraRestrictionEmbedding b m γ =
      x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q))
        (algebraRestrictionEmbedding b' (m * (p + 1))
          ((B).leviEmbedding E' (compositeBlockEquiv hm c γ))) * x⁻¹)
    (ω : GeneralLinear (m * ((p + 1) * q)) F →* Circle)
    (ω' : GeneralLinear (m * (p + 1) * q) F →* Circle)
    (hω : ∀ g, ω' g = ω (x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹))
    (μG : Measure (GeneralLinear (m * ((p + 1) * q)) F))
    (μG' : Measure (GeneralLinear (m * (p + 1) * q) F))
    (hμ : μG = μG'.map fun g =>
      x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹)
    (μH : Measure (GeneralLinear m E))
    (hμH : μH.map (compositeBlockEquiv hm c) = orbitalDescentLeviHaar E' (B))
    (μH' : Measure (GeneralLinear (m * (p + 1)) E')) [μH'.IsHaarMeasure]
    (hK : μH' (integralGL E' (m * (p + 1))) = 1)
    (φ : GeneralLinear (m * ((p + 1) * q)) F → ℂ) (φ' : GeneralLinear (m * (p + 1) * q) F → ℂ)
    (hφ : ∀ g, φ' g = φ (x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹))
    (f' : SchwartzBruhat (GeneralLinear (m * (p + 1)) E'))
    (hmatch : AreWeightedTransferMatching (algebraRestrictionEmbedding b' (m * (p + 1))) ω'
      (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue F).toMonoidHom
        b' κ τ (c e₀ 0)) μG' μH' φ' f') :
    AreWeightedTransferMatching (algebraRestrictionEmbedding b m) ω
      (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue F).toMonoidHom
        b κ σ e₀) μG μH φ
      (normalizedParabolicConstantTerm E' (B) f' ∘ compositeBlockEquiv hm c) := by
  have : μH'.IsMulRightInvariant := TwistedLocalDescent.isMulRightInvariant_generalLinear μH'
  refine areWeightedTransferMatching_composite hm hσ hτ c hc hi hshift hwrap _
    (fun t => (LocalField.residueNormalizedAbsoluteValue F).nonneg t) b b'
    (continuous_algebraRestrictionEmbedding_of_isModuleTopology b' _) κ hκ e₀ hEig x hx ω ω' hω
    μG μG' hμ μH μH' φ φ' hφ f' (normalizedParabolicConstantTerm E' (B) f') hmatch ?_
  intro z hz μA _ _ μZ _ _ νA νZ hνA hνZ hcent
  rw [hμH] at hνA
  have h := nonarchimedeanParabolicOrbitalDescent (B) μH' hK z hz μA μZ νA νZ hνA hνZ hcent f'
  rw [← h]
  congr 3
  exact TwistedLocalDescent.residueNormalizedAbsoluteValue_norm _

end Composite

section Statement

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- Composite constant-term matching (Henniart–Herb §7.8). Let `E'/F` be a cyclic extension of
nonarchimedean local fields of degree `q` and `E ≅ E'^(p+1)` a cyclic `F`-algebra, with
coordinates compatible with the generators, and let `x` conjugate the reindexed restriction
of the block diagonal embedding to the restriction embedding of `GL_m(E)`.
If the test `φ'(g) = φ(x g x⁻¹)`
matches the Schwartz–Bruhat test `f'` on `GL_{m(p+1)}(E')` for the weight `ω'(g) = ω(x g x⁻¹)`
and the cyclic induction factor of `E'/F`, then `φ` matches the normalized constant term of `f'`
composed with the block coordinates, for the cyclic induction factor of `E/F`. The measure on
`GL_{m(p+1)}(E')` gives its integral points volume one and the measure on `GL_m(E)` is carried to
the normalized Levi measure. -/
def CyclicInductionCompositeConstantTermMatchingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : Type v) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra F E]
    (E' : Type w) [Field E'] [ValuativeRel E'] [TopologicalSpace E']
    [IsNonarchimedeanLocalField E'] [Algebra F E'] [IsModuleTopology F E']
    [FiniteDimensional F E'] (m p q : ℕ) (hm : 0 < m)
    [MeasurableSpace (GeneralLinear (m * ((p + 1) * q)) F)]
    [BorelSpace (GeneralLinear (m * ((p + 1) * q)) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    [MeasurableSpace (GeneralLinear (m * (p + 1) * q) F)]
    [BorelSpace (GeneralLinear (m * (p + 1) * q) F)]
    [MeasurableSpace (GeneralLinear (m * (p + 1)) E')]
    [BorelSpace (GeneralLinear (m * (p + 1)) E')]
    [MeasurableSpace ((cyclicInductionSplitBlockShape m (p + 1) hm).Levi E')]
    [BorelSpace ((cyclicInductionSplitBlockShape m (p + 1) hm).Levi E')]
    (σ : E ≃ₐ[F] E) (τ : E' ≃ₐ[F] E'), IsCyclicAlgebra σ ((p + 1) * q) →
    IsCyclicAlgebra τ q →
    ∀ c : E ≃ₐ[F] (Fin (p + 1) → E'), Continuous c → Continuous c.symm →
    (∀ (x : E) (j : Fin p), c (σ x) j.castSucc = c x j.succ) →
    (∀ x : E, c (σ x) (Fin.last p) = τ (c x 0)) →
    ∀ (b : Module.Basis (Fin ((p + 1) * q)) F E) (b' : Module.Basis (Fin q) F E')
      (κ : Fˣ →* Circle), (∀ a : Fˣ, (∃ y : E', Algebra.norm F y = a) → κ a = 1) →
    ∀ e₀ : E, σ e₀ = (-1) ^ (m * ((p + 1) * q - 1)) * e₀ →
    ∀ x : GeneralLinear (m * ((p + 1) * q)) F,
    (∀ γ : GeneralLinear m E, algebraRestrictionEmbedding b m γ =
      x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q))
        (algebraRestrictionEmbedding b' (m * (p + 1))
          ((cyclicInductionSplitBlockShape m (p + 1) hm).leviEmbedding E'
            (compositeBlockEquiv hm c γ))) * x⁻¹) →
    ∀ (ω : GeneralLinear (m * ((p + 1) * q)) F →* Circle)
      (ω' : GeneralLinear (m * (p + 1) * q) F →* Circle),
    (∀ g, ω' g =
      ω (x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹)) →
    ∀ (μG : Measure (GeneralLinear (m * ((p + 1) * q)) F))
      (μG' : Measure (GeneralLinear (m * (p + 1) * q) F)),
    μG = μG'.map (fun g =>
      x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹) →
    ∀ μH : Measure (GeneralLinear m E),
    μH.map (compositeBlockEquiv hm c) =
      orbitalDescentLeviHaar E' (cyclicInductionSplitBlockShape m (p + 1) hm) →
    ∀ (μH' : Measure (GeneralLinear (m * (p + 1)) E')), μH'.IsHaarMeasure →
    μH' (integralGL E' (m * (p + 1))) = 1 →
    ∀ (φ : GeneralLinear (m * ((p + 1) * q)) F → ℂ)
      (φ' : GeneralLinear (m * (p + 1) * q) F → ℂ),
    (∀ g, φ' g =
      φ (x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) g * x⁻¹)) →
    ∀ f' : SchwartzBruhat (GeneralLinear (m * (p + 1)) E'),
    AreWeightedTransferMatching (algebraRestrictionEmbedding b' (m * (p + 1))) ω'
      (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue F).toMonoidHom
        b' κ τ (c e₀ 0)) μG' μH' φ' f' →
    AreWeightedTransferMatching (algebraRestrictionEmbedding b m) ω
      (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue F).toMonoidHom
        b κ σ e₀) μG μH φ
      (normalizedParabolicConstantTerm E' (cyclicInductionSplitBlockShape m (p + 1) hm) f' ∘
        compositeBlockEquiv hm c)

/-- Proof of `CyclicInductionCompositeConstantTermMatchingStatement` by
`areWeightedTransferMatching_compositeConstantTerm`. -/
theorem cyclicInductionCompositeConstantTermMatching :
    CyclicInductionCompositeConstantTermMatchingStatement.{u, v, w} := by
  intro F _ _ _ _ E _ _ _ _ E' _ _ _ _ _ _ _ m p q hm _ _ _ _ _ _ _ _ _ _ σ τ hσ hτ c hc hi
    hshift hwrap b b' κ hκ e₀ hEig x hx ω ω' hω μG μG' hμ μH hμH μH' _ hK φ φ' hφ f' hmatch
  exact areWeightedTransferMatching_compositeConstantTerm hm hσ hτ c hc hi hshift hwrap b b' κ hκ
    e₀ hEig x hx ω ω' hω μG μG' hμ μH hμH μH' hK φ φ' hφ f' hmatch

end Statement

end Langlands.BaseChange
