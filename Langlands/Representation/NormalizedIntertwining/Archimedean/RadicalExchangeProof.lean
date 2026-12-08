import Langlands.Representation.NormalizedIntertwining.Archimedean.RadicalExchange
import Langlands.Representation.NormalizedIntertwining.Archimedean.WeylCovariantExchange

/-! # Proof of the exchange of the forward and reverse radical integrals over `ℝ` and `ℂ` -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear MeasureTheory MeasureTheory.Measure BlockShape
open Langlands.Archimedean
open scoped ENNReal NNReal

variable {F : Type} [RCLike F]

local instance glBorelRX {n : ℕ} : MeasurableSpace (Langlands.GeneralLinear n F) := borel _
local instance glBorelSpaceRX {n : ℕ} : BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩
local instance matrixSecondCountableRX {n : ℕ} :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
local instance glSecondCountableRX {n : ℕ} :
    SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology
local instance compactSpaceRX {n : ℕ} : CompactSpace (unitaryCompact F n) :=
  isCompact_iff_compactSpace.mp (Stages.isCompact_unitaryCompact' n)
local instance targetBorelRX {n : ℕ} (A : BlockShape n) (τ : Equiv.Perm (Fin A.length)) :
    MeasurableSpace (targetRadical F A τ) := borel _

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The modulus of the common radical times the scaling of the forward coordinates is the
scaling of the target radical. -/
theorem commonRadicalModulus_mul_forwardScale (m : B.Levi F) :
    commonRadicalModulus B σ m * forwardScale B σ m = targetScale B σ m := by
  let A' := permutedShape B σ
  let f : A'.UpperPair → ℝ≥0 := fun ij =>
    orderedBlockScale A' (permutedLevi B σ m) ij.val.1 ij.val.2
  have hT : targetScale B σ m = ∏ ij : A'.UpperPair, f ij :=
    Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun _ => trivial) _ _ fun _ => rfl
  have hC : commonRadicalModulus B σ m =
      ∏ ij : {ij : A'.UpperPair // σ⁻¹ ij.val.1 < σ⁻¹ ij.val.2}, f ij.val := rfl
  have hne : ∀ ij : A'.UpperPair, σ⁻¹ ij.val.1 ≠ σ⁻¹ ij.val.2 := fun ij h =>
    ij.property.ne (σ⁻¹.injective h)
  have hF : forwardScale B σ m =
      ∏ ij : {ij : A'.UpperPair // ¬σ⁻¹ ij.val.1 < σ⁻¹ ij.val.2}, f ij.val := by
    refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun ij => ?_) _ _ fun _ => rfl
    exact ⟨fun h h' => lt_asymm h h', fun h => (lt_or_gt_of_ne (hne ij)).resolve_left h⟩
  rw [hT, hC, hF]
  exact Fintype.prod_subtype_mul_prod_subtype _ f


theorem conj_commonRadicalPoint_mem (z : CommonRadicalCoordinates B σ → F) :
    weylRepresentative F B σ * commonRadicalPoint B σ z * (weylRepresentative F B σ)⁻¹ ∈
      (permutedShape B σ).unipotentSubgroup F := by
  obtain ⟨u, hu, hue⟩ := Subgroup.mem_map.mp (commonRadicalPoint_mem_target (F := F) B σ z)
  rw [← hue]
  convert hu using 1
  change weylRepresentative F B σ * ((weylRepresentative F B σ)⁻¹ * u *
    (weylRepresentative F B σ)⁻¹⁻¹) * (weylRepresentative F B σ)⁻¹ = u
  group

theorem forwardRadicalPoint_eq_inversionRadical (x : InversionCoordinates B σ → F) :
    forwardRadicalPoint B σ x =
      (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * weylRepresentative F B σ := by
  rw [forwardRadicalPoint, MulAut.conj_apply, inv_inv]

theorem reverseRadicalPoint_eq_inversionRadical
    (y : InversionCoordinates (permutedShape B σ) σ⁻¹ → F) :
    reverseRadicalPoint B σ y =
      (weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ)⁻¹ *
        inversionRadical F (permutedShape B σ) σ⁻¹ y *
          (weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ) := by
  rw [reverseRadicalPoint, MulAut.conj_apply, inv_inv]
  rfl

variable [MeasurableSpace F] [BorelSpace F]

/-- The exchange of the forward and reverse radical integrals for an arbitrary Haar measure on
`K`, with `K` carrying the subspace σ-algebra of the Borel σ-algebra of `GL_N(F)`. -/
theorem integral_exchange_haar (μ : Measure F) [μ.IsAddHaarMeasure]
    (μK : Measure (unitaryCompact F N)) [μK.IsHaarMeasure]
    (Ψ : Langlands.GeneralLinear N F → ℂ) (hΨ : Measurable Ψ)
    (hΨM : ∀ (m : B.Levi F) x,
      Ψ (B.leviEmbedding F m * x) = ((commonRadicalModulus B σ m : ℝ) : ℂ) * Ψ x)
    (hΨa : ∀ z x, Ψ (commonRadicalPoint B σ z * x) = Ψ x)
    (hint : Integrable (fun p : unitaryCompact F N × (InversionCoordinates B σ → F) =>
        Ψ (forwardRadicalPoint B σ p.2 * p.1.val)) (μK.prod (Measure.pi fun _ => μ))) :
    ∫ k, ∫ x, Ψ (forwardRadicalPoint B σ x * k.val) ∂(Measure.pi fun _ => μ) ∂μK =
      ∫ k, ∫ y, Ψ (reverseRadicalPoint B σ y * k.val) ∂(Measure.pi fun _ => μ) ∂μK := by
  have hK := isMulInvariant_eq_smul_of_compactSpace μK (compactHaar (F := F) N)
  set c := haarScalarFactor μK (compactHaar (F := F) N)
  have hc : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hK
    exact (NeZero.ne μK) hK
  have e1 : ∫ k, ∫ x, Ψ (forwardRadicalPoint B σ x * k.val) ∂(Measure.pi fun _ => μ) ∂μK =
      ((c : ℝ≥0∞).toReal) • ∫ k, ∫ x, Ψ (forwardRadicalPoint B σ x * k.val)
        ∂(Measure.pi fun _ => μ) ∂(compactHaar N) :=
    (congrArg (fun ν : Measure (unitaryCompact F N) =>
      ∫ k, ∫ x, Ψ (forwardRadicalPoint B σ x * k.val) ∂(Measure.pi fun _ => μ) ∂ν) hK).trans
      (integral_smul_measure _ _)
  have e2 : ∫ k, ∫ y, Ψ (reverseRadicalPoint B σ y * k.val) ∂(Measure.pi fun _ => μ) ∂μK =
      ((c : ℝ≥0∞).toReal) • ∫ k, ∫ y, Ψ (reverseRadicalPoint B σ y * k.val)
        ∂(Measure.pi fun _ => μ) ∂(compactHaar N) :=
    (congrArg (fun ν : Measure (unitaryCompact F N) =>
      ∫ k, ∫ y, Ψ (reverseRadicalPoint B σ y * k.val) ∂(Measure.pi fun _ => μ) ∂ν) hK).trans
      (integral_smul_measure _ _)
  rw [hK, Measure.prod_smul_left] at hint
  have hc0 : ((c : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc
  have hint' := (integrable_smul_measure hc0 ENNReal.coe_ne_top).1 hint
  have main := integral_exchange_weylCoordinates B σ μ Ψ hΨ (commonRadicalModulus B σ)
    (commonRadicalModulus_mul_forwardScale B σ) hΨM hΨa hint'
  exact e1.trans ((congrArg (fun t : ℂ => ((c : ℝ≥0∞).toReal) • t) main).trans e2.symm)

omit [MeasurableSpace F] [BorelSpace F] in
theorem borel_unitaryCompact_eq :
    (borel (unitaryCompact F N) : MeasurableSpace (unitaryCompact F N)) =
      Subtype.instMeasurableSpace :=
  (BorelSpace.measurable_eq (α := unitaryCompact F N)).symm

variable (F) in
/-- **The exchange of the forward and reverse radical integrals** over an `RCLike` field with its
Borel σ-algebra. -/
theorem radicalExchangeFor : RadicalExchangeFor F := by
  intro N
  have key : ∀ m : MeasurableSpace (unitaryCompact F N), m = Subtype.instMeasurableSpace →
      letI := m
      ∀ (μ : Measure F), μ.IsAddHaarMeasure →
      ∀ (μK : Measure (unitaryCompact F N)), μK.IsHaarMeasure →
      ∀ (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
        (Ψ : Langlands.GeneralLinear N F → ℂ), Measurable Ψ →
        (∀ c ∈ B.unipotentSubgroup F,
          weylRepresentative F B σ * c * (weylRepresentative F B σ)⁻¹ ∈
            (permutedShape B σ).unipotentSubgroup F →
          ∀ g, Ψ (c * g) = Ψ g) →
        (∀ (m : B.Levi F) g,
          Ψ (B.leviEmbedding F m * g) = ((commonRadicalModulus B σ m : ℝ) : ℂ) * Ψ g) →
        Integrable (fun p : unitaryCompact F N × (InversionCoordinates B σ → F) =>
            Ψ ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ p.2 *
              weylRepresentative F B σ * p.1.val))
          (μK.prod (Measure.pi fun _ => μ)) →
        ∫ k, ∫ x, Ψ ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x *
            weylRepresentative F B σ * k.val) ∂(Measure.pi fun _ => μ) ∂μK =
          ∫ k, ∫ y, Ψ ((weylRepresentative F (permutedShape B σ) σ⁻¹ *
              weylRepresentative F B σ)⁻¹ *
            inversionRadical F (permutedShape B σ) σ⁻¹ y *
              (weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ) *
                k.val) ∂(Measure.pi fun _ => μ) ∂μK := by
    intro m hm
    subst hm
    intro μ hμ μK hμK B σ Ψ hΨ hC hM hint
    have hΨa : ∀ z x, Ψ (commonRadicalPoint B σ z * x) = Ψ x := fun z x =>
      hC _ (commonRadicalPoint_mem_source B σ z) (conj_commonRadicalPoint_mem B σ z) x
    have hfun : (fun p : unitaryCompact F N × (InversionCoordinates B σ → F) =>
        Ψ ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ p.2 *
          weylRepresentative F B σ * p.1.val)) =
        fun p => Ψ (forwardRadicalPoint B σ p.2 * p.1.val) :=
      funext fun p => congrArg (fun g => Ψ (g * p.1.val))
        (forwardRadicalPoint_eq_inversionRadical B σ p.2).symm
    have hint' : Integrable (fun p : unitaryCompact F N × (InversionCoordinates B σ → F) =>
        Ψ (forwardRadicalPoint B σ p.2 * p.1.val)) (μK.prod (Measure.pi fun _ => μ)) :=
      hfun ▸ hint
    have h := integral_exchange_haar B σ μ μK Ψ hΨ hM hΨa hint'
    refine Eq.trans ?_ (h.trans ?_)
    · refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact congrArg (fun g => Ψ (g * k.val)) (forwardRadicalPoint_eq_inversionRadical B σ x).symm
    · refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      exact congrArg (fun g => Ψ (g * k.val)) (reverseRadicalPoint_eq_inversionRadical B σ y)
  exact key (borel _) borel_unitaryCompact_eq

/-- **The exchange of the forward and reverse radical integrals for `GL_N(ℝ)` and `GL_N(ℂ)`.** -/
theorem radicalExchange : RadicalExchangeStatement :=
  ⟨radicalExchangeFor ℝ, radicalExchangeFor ℂ⟩

end Langlands.NormalizedIntertwining.Archimedean
