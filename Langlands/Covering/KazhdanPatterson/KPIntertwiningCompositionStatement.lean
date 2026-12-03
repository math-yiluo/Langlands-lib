import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIntegral
import Langlands.Group.GL.IntegralSubgroup
import Langlands.Group.GL.UpperBruhatFiltration
import Langlands.LocalField.ResidueNormalization

/-! # Length-additive composition of standard genuine intertwining integrals -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutationInversionCount)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open MeasureTheory TopologicalSpace

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

private theorem inducingCharacter_ext (P Q : KPPrincipalSeriesCharacter σ D ε)
    (hΩ : P.subgroup = Q.subgroup)
    (hχ : ∀ x : P.subgroup, P.character x = Q.character ⟨x.val, hΩ ▸ x.property⟩) : P = Q := by
  cases P
  cases Q
  cases hΩ
  have h := MonoidHom.ext hχ
  cases h
  rfl

/-- The two successive pullbacks use inverse conjugation by the product of the lifts. -/
theorem KPPrincipalSeriesCharacter.weylTwist_mul (P : KPPrincipalSeriesCharacter σ D ε)
    {w₁ w₂ : Equiv.Perm (Fin r)} {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = GeneralLinear.permutation r F w₁)
    (h₂ : projection σ g₂ = GeneralLinear.permutation r F w₂)
    (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation r F (w₁ * w₂)) :
    (P.weylTwist h₂).weylTwist h₁ = P.weylTwist h₁₂ := by
  have hconj (x : leviPreimage (GeneralLinear.BlockShape.singletons r) σ) :
      torusPermutationConj σ h₂ (torusPermutationConj σ h₁ x) = torusPermutationConj σ h₁₂ x := by
    apply Subtype.ext
    change g₂⁻¹ * (g₁⁻¹ * x.val * g₁) * g₂ = (g₁ * g₂)⁻¹ * x.val * (g₁ * g₂)
    group
  refine inducingCharacter_ext _ _ ?_ ?_
  · ext x
    change torusPermutationConj σ h₂ (torusPermutationConj σ h₁ x) ∈ P.subgroup ↔
      torusPermutationConj σ h₁₂ x ∈ P.subgroup
    rw [hconj]
  · intro x
    change P.character ⟨torusPermutationConj σ h₂ (torusPermutationConj σ h₁ x.val), _⟩ =
      P.character ⟨torusPermutationConj σ h₁₂ x.val, _⟩
    exact congrArg P.character (Subtype.ext (hconj x.val))

variable (σ D) (hn : (n : F) ≠ 0)

/-- The integral elements of the lifted inversion subgroup are those whose underlying
    matrices lie in `GL_r(𝒪_F)`. -/
def kpIntegralIntertwiningSubgroup (g : σ.Extension) : Subgroup (kpIntertwiningSubgroup σ D hn g) :=
  (GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)).comap
    ((projection σ).comp (kpIntertwiningSubgroup σ D hn g).subtype)

/-- Haar scale of the standard integral for `w`, relative to one additive Haar measure
    on the field. The integral inversion subgroup has mass `μF(𝒪_F) ^ ℓ(w)`. -/
def IsKPIntertwiningHaarMeasure (μF : @Measure F (borel F))
    (w : Equiv.Perm (Fin r)) (g : σ.Extension)
    (μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)) : Prop :=
  letI := D.topology
  letI := kpIntertwiningBorel σ D hn g
  μ.IsHaarMeasure ∧ μ (kpIntegralIntertwiningSubgroup σ D hn g : Set _) =
    μF (FML.ringOfIntegers F : Set F) ^ permutationInversionCount r w

private theorem isCompact_integralIntertwiningSubgroup (g : σ.Extension) :
    letI := D.topology
    IsCompact (kpIntegralIntertwiningSubgroup σ D hn g : Set (kpIntertwiningSubgroup σ D hn g)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : T2Space F := LocalFieldTopology.t2Space F
  let B := GeneralLinear.BlockShape.singletons r
  let P := kpIntertwiningSubgroup σ D hn g
  let K := GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)
  let hA := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  let s := (blockUnipotentSplitting B n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center hA).default
  let S : Set (B.unipotentSubgroup F) := Subtype.val ⁻¹' (K : Set (GeneralLinear r F))
  have hK : IsCompact (K : Set (GeneralLinear r F)) :=
    GeneralLinearGroup.isCompact_integralSubgroup _ _
      (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
  have hS : IsCompact S := (B.isClosed_unipotentSubgroup F).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hs : Continuous s.val :=
    continuous_blockUnipotentSplitting n hn D (projection_surjective σ) σ.ker_projection_le_center hA B
  have hP := isClosed_kpIntertwiningSubgroup σ D hn g
  have hEq : (kpIntegralIntertwiningSubgroup σ D hn g : Set P) =
      Subtype.val ⁻¹' (s.val '' S ∩ (P : Set σ.Extension)) := by
    ext x
    change projection σ x.val ∈ K ↔ x.val ∈ s.val '' S ∩ (P : Set σ.Extension)
    constructor
    · intro hx
      obtain ⟨a, ha⟩ : x.val ∈ s.val.range := x.property.1
      refine ⟨⟨a, ?_, ha⟩, x.property⟩
      change a.val ∈ K
      rw [← s.property a, ha]
      exact hx
    · rintro ⟨⟨a, ha, he⟩, _⟩
      rw [← he, s.property]
      exact ha
  rw [hEq]
  exact hP.isClosedEmbedding_subtypeVal.isCompact_preimage ((hS.image hs).inter_right hP)

/-- Every additive Haar scale on the field induces a Haar measure with the specified
    mass on the integral inversion subgroup. -/
theorem exists_kpIntertwiningNormalizedHaarMeasure (μF : @Measure F (borel F))
    (hF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (w : Equiv.Perm (Fin r)) (g : σ.Extension) :
    ∃ μ, IsKPIntertwiningHaarMeasure σ D hn μF w g μ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let U := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace U := kpIntertwiningBorel σ D hn g
  let : BorelSpace U := ⟨rfl⟩
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : μF.IsAddHaarMeasure := hF
  let O := FML.ringOfIntegers F
  have hopen : IsOpen (O : Set F) := Valuation.isOpen_integer (v := ValuativeRel.valuation F)
  let K := kpIntegralIntertwiningSubgroup σ D hn g
  have hK : IsOpen (K : Set U) := (GeneralLinearGroup.isOpen_integralSubgroup _ _ hopen).preimage
    (D.continuous_projection.comp continuous_subtype_val)
  let K₀ : PositiveCompacts U := ⟨⟨(K : Set U), isCompact_integralIntertwiningSubgroup σ D hn g⟩, by
    change (interior (K : Set U)).Nonempty
    rw [hK.interior_eq]
    exact ⟨1, K.one_mem⟩⟩
  have hpos : μF (O : Set F) ≠ 0 := hopen.measure_ne_zero μF ⟨1, O.one_mem⟩
  have hfin : μF (O : Set F) ≠ ⊤ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall F 1).measure_ne_top
  let a := μF (O : Set F) ^ permutationInversionCount r w
  have ha : a ≠ 0 := pow_ne_zero _ hpos
  have hₐ : a ≠ ⊤ := ENNReal.pow_ne_top hfin
  refine ⟨a • Measure.haarMeasure K₀, Measure.IsHaarMeasure.smul (Measure.haarMeasure K₀) ha hₐ, ?_⟩
  change (a • Measure.haarMeasure K₀) K₀ = a
  rw [Measure.smul_apply, Measure.haarMeasure_self, smul_eq_mul, mul_one]

/-- Kazhdan–Patterson, Proposition I.2.3(a), with product lifts and compatible Haar scale.
    Starting with the two absolutely convergent integrals at a length-additive product,
    their composition realizes the absolutely convergent integral for that product. -/
def KPIntertwiningCompositionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (P : KPPrincipalSeriesCharacter σ D ε)
    (w₁ w₂ : Equiv.Perm (Fin r)) (g₁ g₂ : σ.Extension)
    (h₁ : projection σ g₁ = GeneralLinear.permutation r F w₁)
    (h₂ : projection σ g₂ = GeneralLinear.permutation r F w₂),
    permutationInversionCount r (w₁ * w₂) = permutationInversionCount r w₁ +
      permutationInversionCount r w₂ →
    let h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation r F (w₁ * w₂) := by
      rw [map_mul, h₁, h₂, map_mul]
    letI : MeasurableSpace F := borel F
    ∀ (μF : Measure F), μF.IsAddHaarMeasure →
    ∀ (μ₁ : @Measure (kpIntertwiningSubgroup σ D hn g₁) (kpIntertwiningBorel σ D hn g₁))
      (μ₂ : @Measure (kpIntertwiningSubgroup σ D hn g₂) (kpIntertwiningBorel σ D hn g₂))
      (μ₁₂ : @Measure (kpIntertwiningSubgroup σ D hn (g₁ * g₂))
        (kpIntertwiningBorel σ D hn (g₁ * g₂))),
    IsKPIntertwiningHaarMeasure σ D hn μF w₁ g₁ μ₁ →
    IsKPIntertwiningHaarMeasure σ D hn μF w₂ g₂ μ₂ →
    IsKPIntertwiningHaarMeasure σ D hn μF (w₁ * w₂) (g₁ * g₂) μ₁₂ →
    let Q := P.weylTwist h₂
    ∀ (I₂ : KPPrincipalSeriesIntertwiner hn P Q)
      (I₁ : KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist h₁)),
    HasKPIntertwiningIntegral hn P h₂ μ₂ I₂ → HasKPIntertwiningIntegral hn Q h₁ μ₁ I₁ →
    let I := Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn Q) I₁ (P.weylTwist_mul h₁ h₂ h₁₂)
    HasKPIntertwiningIntegral hn P h₁₂ μ₁₂ (I.comp I₂)

end Langlands.KazhdanPatterson
