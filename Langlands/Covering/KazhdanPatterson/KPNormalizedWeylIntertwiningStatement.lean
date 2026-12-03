import Langlands.Covering.KazhdanPatterson.KPIntertwiningRationalityStatement
import Langlands.Covering.KazhdanPatterson.KPIntertwiningCompositionStatement

/-! # The rational Weyl identity for normalized genuine intertwiners -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutationInversions)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- The subgroup and its character determine the inducing datum. -/
theorem KPPrincipalSeriesCharacter.eq_of_subgroup_character
    (P Q : KPPrincipalSeriesCharacter σ D ε) (hS : P.subgroup = Q.subgroup)
    (hω : ∀ x : P.subgroup, P.character x = Q.character ⟨x.val, hS ▸ x.property⟩) : P = Q := by
  cases P
  cases Q
  cases hS
  have h := MonoidHom.ext hω
  cases h
  rfl

/-- The identity tuple gives the original genuine inducing datum. -/
theorem KPPrincipalSeriesCharacter.unramifiedTwist_one :
    KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P 1 = P := by
  refine KPPrincipalSeriesCharacter.eq_of_subgroup_character
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P 1) P rfl ?_
  intro x
  change P.character x * kpUnramifiedTorusCharacter hϖ σ (1 : Fin (s + 1) → ℂˣ) x.val = P.character x
  simp [kpUnramifiedTorusCharacter]

variable {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
  (hg : projection σ g = GeneralLinear.permutation (s + 1) F w)

/-- Specialization of a family at the identity parameters, as a map between
    the two original smooth principal series. -/
def kpUnramifiedIntertwinerAtOne (R : KPUnramifiedIntertwinerFamily hϖ hn P hg) :
    KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg) :=
  Eq.ndrec (motive := fun Q => KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist hg))
    (R 1) (P.unramifiedTwist_one hϖ)

/-- A pole-cleared standard operator realized by the Laurent continuation
    from the convergence chamber at the original inducing data. -/
def IsKPRegularizedIntertwinerAt
    (μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g))
    (J : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)) : Prop :=
  ∃ R : KPUnramifiedIntertwinerFamily hϖ hn P hg,
    IsKPRegularizedIntegralFamily hϖ hn P hg H c hA hσ μ R ∧
      kpUnramifiedIntertwinerAtOne hϖ hn P hg R = J

private theorem continuous_centralCharacter : letI := D.topology; Continuous P.centralCharacter := by
  let : TopologicalSpace σ.Extension := D.topology
  exact P.continuous_character.comp (continuous_subtype_val.subtype_mk _)

/-- The product of conductor and Haar factors multiplying the regularized
    intertwiner in the numerator of Kazhdan–Patterson's normalization. -/
def kpIntertwiningNormalizationScale (m : ℝ) (w : Equiv.Perm (Fin (s + 1))) : ℂ :=
  ∏ ij ∈ permutationInversions (s + 1) w,
    let χ := kpRootPowerCharacter σ H c n hA hσ P.centralCharacter ij.1 ij.2
    (kpIntertwiningConductorScale n m χ
      (continuous_kpRootPowerCharacter σ H c hA hσ D hn P.centralCharacter
        (continuous_centralCharacter P) ij.1 ij.2) : ℂ)

/-- At fixed cover the Weyl composition of the normalized operators, after
    clearing all the normalization denominators. -/
def KPNormalizedWeylIntertwiningAtCover : Prop :=
  ∀ (P : KPPrincipalSeriesCharacter σ D ε) (w₁ w₂ : Equiv.Perm (Fin (s + 1)))
    (g₁ g₂ : σ.Extension)
    (h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F w₁)
    (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂),
    let h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F (w₁ * w₂) := by
      rw [map_mul, h₁, h₂, map_mul]
    ∀ (ϖ : Fˣ) (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ),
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
    ∀ (J₂ : KPPrincipalSeriesIntertwiner hn P Q)
      (J₁ : KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist h₁))
      (J₁₂ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₁₂)),
    IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ h₂ μ₂ J₂ →
    IsKPRegularizedIntertwinerAt hϖ hn Q H c hA hσ h₁ μ₁ J₁ →
    IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ h₁₂ μ₁₂ J₁₂ →
    let J₁' := Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn Q) J₁ (P.weylTwist_mul h₁ h₂ h₁₂)
    let χ := kpRootPowerCharacter σ H c n hA hσ P.centralCharacter
    let χ' := kpRootPowerCharacter σ H c n hA hσ Q.centralCharacter
    let d₁ := kpIntertwiningNormalizingDenominator ϖ w₁ χ'
    let d₂ := kpIntertwiningNormalizingDenominator ϖ w₂ χ
    let d₁₂ := kpIntertwiningNormalizingDenominator ϖ (w₁ * w₂) χ
    let m := (μF (FML.ringOfIntegers F : Set F)).toReal
    let a₁ := kpIntertwiningNormalizationScale hn Q H c hA hσ m w₁
    let a₂ := kpIntertwiningNormalizationScale hn P H c hA hσ m w₂
    let a₁₂ := kpIntertwiningNormalizationScale hn P H c hA hσ m (w₁ * w₂)
    (d₁ * d₂ * a₁₂) • J₁₂ = (d₁₂ * a₁ * a₂) • (J₁'.comp J₂)

/-- Kazhdan–Patterson, Theorem I.2.6. Weyl composition is an identity of
    the normalized rational families, expressed at every character after
    multiplication by all three scalar denominators. -/
def KPNormalizedWeylIntertwiningStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (s n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ) (hc : (typeASteinbergProjection (s + 1) F).ker ≤
      Subgroup.center (TypeASteinbergGroup (s + 1) F))
      (ψ : (typeASteinbergProjection (s + 1) F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) hσ,
      KPNormalizedWeylIntertwiningAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ

end Langlands.KazhdanPatterson
