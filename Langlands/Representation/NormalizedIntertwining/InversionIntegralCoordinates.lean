import Langlands.Representation.NormalizedIntertwining.InversionLeviAction
import Langlands.Representation.Plancherel.NestedStandardIntertwiningIntegral
import Langlands.Representation.Plancherel.StandardIntertwiningScalarBounds
import Langlands.Representation.CompactCoefficient.FixedLevelFiniteness
import Langlands.Representation.CuspidalSupport.SupercuspidalRemarksGeneric

/-! # The standard intertwining integral in inversion coordinates -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) {N : ℕ} (B : BlockShape N)

/-- The product of integral maximal compact subgroups is open in the product Levi. -/
def maximalCompactLeviOpen :
    letI := T.topology
    OpenSubgroup (B.Levi F.Carrier) := by
  let := T.topology
  exact ⟨maximalCompactLevi T B,
    isOpen_set_pi Set.finite_univ fun i _ => (maximalCompactOpen T (N := B.size i)).isOpen⟩

variable {B} {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ}

/-- Unramified twists are trivial on the compact Levi. -/
theorem leviTensor_compact_apply (m : maximalCompactLevi T B) :
    letI := T.topology
    (leviTensor T B π s).representation m.val = blockTensorRepresentation T B π m.val := by
  let := T.topology
  change B.blockTensor (fun i => (twistedBlocks T B π s i).representation) m.val = _
  rw [blockTensor_twistedBlocks]
  have hm (i : Fin B.length) : (T.determinantComplexPower (B.size i) (s i) (m.val i) : ℂ) = 1 := by
    rw [T.determinantComplexPower_apply, determinantNorm_eq_one_of_mem_integralSubgroup _
      (m.prop i (Set.mem_univ _))]
    simp
  simp only [hm, Finset.prod_const_one, one_smul]
  rfl

/-- A compact Levi element acts on evaluation by the untwisted block action. -/
theorem inducedEval_compactLevi_mul (f : induced T B π s) (m : maximalCompactLevi T B)
    (g : GeneralLinear N F.Carrier) :
    inducedEval f (B.leviEmbedding F.Carrier m.val * g) =
      blockTensorRepresentation T B π m.val (inducedEval f g) := by
  let := T.topology
  let q := B.leviInParabolic F.Carrier m.val
  let y : BlockTensor T B π := inducedEval f g
  let L : Representation ℂ (B.Levi F.Carrier) (BlockTensor T B π) :=
    B.blockTensor (fun i => (twistedBlocks T B π s i).representation)
  have hδ : T.leviHalfModulus B m.val = 1 := by
    apply (T.leviHalfModulus_eq_one B _).mpr
    rw [T.leviModulus_apply]
    have hm (i : Fin B.length) : T.determinantNorm (B.size i) (m.val i) = 1 :=
      determinantNorm_eq_one_of_mem_integralSubgroup _ (m.prop i (Set.mem_univ _))
    simp only [hm, one_pow, div_one, Finset.prod_const_one]
  calc
    _ = inducingAction π s q y := inducedEval_parabolic_mul f q g
    _ = (T.parabolicHalfModulus B q : ℂ) • (L (B.leviProjection F.Carrier q)) y := rfl
    _ = L m.val y := by
      rw [show T.parabolicHalfModulus B q = 1 from (T.parabolicHalfModulus_section B _).trans hδ,
        Units.val_one, one_smul, show B.leviProjection F.Carrier q = m.val from
          B.leviProjection_section F.Carrier _]
    _ = _ := congrArg (fun A : Module.End ℂ (BlockTensor T B π) => A y)
      (leviTensor_compact_apply T (π := π) (s := s) m)

/-- Taking a smooth dual is insensitive to an unramified twist of the block factors. -/
private theorem smoothDual_leviTensor_iff (ℓ : Module.Dual ℂ (BlockTensor T B π)) :
    letI := T.topology
    IsSmoothVector (leviTensor T B π s).representation.dual ℓ ↔
      IsSmoothVector (blockTensorRepresentation T B π).dual ℓ := by
  let := T.topology
  let K := maximalCompactLeviOpen T B
  have h {ρ ρ' : Representation ℂ (B.Levi F.Carrier) (BlockTensor T B π)}
      (heq : ∀ m ∈ K, ρ m = ρ' m) (hℓ : IsSmoothVector ρ.dual ℓ) :
      IsSmoothVector ρ'.dual ℓ := by
    obtain ⟨L, hL⟩ := SupercuspidalRemarks.exists_openSubgroup_invariant_of_isSmoothVector_dual ρ hℓ
    apply CompactCoefficientClass.isSmoothVector_dual_of_invariant ρ' (L ⊓ K)
    intro m hm y
    rw [← heq m hm.2]
    exact hL m hm.1 y
  exact ⟨h fun m hm => leviTensor_compact_apply T ⟨m, hm⟩,
    h fun m hm => (leviTensor_compact_apply T (π := π) (s := s) ⟨m, hm⟩).symm⟩

/-- The actual section is locally constant as a function of its evaluation point. -/
theorem inducedEval_isLocallyConstant (f : induced T B π s) :
    letI := T.topology
    IsLocallyConstant (inducedEval f) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  exact Induction.eval_isLocallyConstant (B.parabolic F.Carrier) (inducingAction π s) f

variable (σ : Equiv.Perm (Fin B.length))

set_option maxHeartbeats 1200000 in
/-- The standard integral uses the product of the additive coordinate measures,
and its scalar tests may use the untwisted product Levi action. -/
theorem isIntertwiningIntegral_iff_coordinates [MeasurableSpace F.Carrier]
    (μ : Measure F.Carrier) (A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)) :
    letI := T.topology
    ∀ [BorelSpace F.Carrier], IsIntertwiningIntegral μ σ π s A ↔
      ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier),
        SmoothWeakIntegral.HasIntegral (blockTensorRepresentation T B π)
          (Measure.pi fun _ : InversionCoordinates B σ => μ)
          (fun x => inducedEval f ((weylRepresentative B σ)⁻¹ * inversionRadical B σ x * g))
          ((PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).symm (inducedEval (A f) g)) := by
  let := T.topology
  intro _
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.secondCountableTopology
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let := T.generalLinearTopologicalGroup N
  let U := targetRadical F B σ
  let Q := StandardIntertwining.QuotientSpace (U := B.unipotentSubgroup F.Carrier) U
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let χ := B.leviEquivContinuous F.Carrier
  let ν := Measure.pi fun _ : InversionCoordinates B σ => μ
  let q : (InversionCoordinates B σ → F.Carrier) → Q := inversionQuotientPoint B σ
  have hq : Measurable q := (continuous_inversionQuotientPoint B σ T).measurable
  let w := weylRepresentative (F := F) B σ
  let P (f : induced T B π s) (g : GeneralLinear N F.Carrier) :=
    StandardIntertwining.integrand B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) U (embeddedInducing T B π s) (w⁻¹ * g) (toLeviTwisted f)
  let J (f : induced T B π s) (g : GeneralLinear N F.Carrier) :=
    (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).symm (inducedEval (A f) g)
  let E : Representation ℂ (B.leviSubgroup F.Carrier) (BlockTensor T B π) :=
    (embeddedInducing T B π s).representation
  have hP (f : induced T B π s) (g : GeneralLinear N F.Carrier) (x : InversionCoordinates B σ → F.Carrier) :
      P f g (q x) = inducedEval f (w⁻¹ * inversionRadical B σ x * g) := by
    change inducedEval f ((w⁻¹ * inversionRadical B σ x * (w⁻¹)⁻¹) * (w⁻¹ * g)) = _
    congr 1
    group
  have hTest (f : induced T B π s) (g : GeneralLinear N F.Carrier) :
      SmoothWeakIntegral.HasIntegral E (Measure.map q ν) (P f g) (J f g) ↔
        SmoothWeakIntegral.HasIntegral (blockTensorRepresentation T B π) ν
          (fun x => inducedEval f (w⁻¹ * inversionRadical B σ x * g)) (J f g) := by
    refine (SmoothWeakIntegral.hasIntegral_comp_continuousMulEquiv_iff E χ
      (Measure.map q ν) (P f g) (J f g)).symm.trans ?_
    have hrep : E.comp χ.toMonoidHom = (leviTensor T B π s).representation := by
      apply MonoidHom.ext
      intro m
      change (leviTensor T B π s).representation (χ.symm (χ m)) = _
      rw [χ.symm_apply_apply]
      rfl
    rw [hrep]
    have hscalar (ℓ : Module.Dual ℂ (BlockTensor T B π)) :
        (Integrable (fun z => ℓ (P f g z)) (Measure.map q ν) ∧
          (∫ z, ℓ (P f g z) ∂Measure.map q ν) = ℓ (J f g)) ↔
        Integrable (fun x => ℓ (inducedEval f (w⁻¹ * inversionRadical B σ x * g))) ν ∧
          (∫ x, ℓ (inducedEval f (w⁻¹ * inversionRadical B σ x * g)) ∂ν) = ℓ (J f g) := by
      have hloc : IsLocallyConstant (P f g) :=
        StandardIntertwining.integrand_isLocallyConstant B.generalSemidirectDecomposition
          (B.isClosed_unipotentSubgroup F.Carrier) U (embeddedInducing T B π s)
          (w⁻¹ * g) (toLeviTwisted f)
      have hm : AEStronglyMeasurable (fun z => ℓ (P f g z)) (Measure.map q ν) :=
        (hloc.comp (fun z => ℓ z)).continuous.aestronglyMeasurable
      rw [integrable_map_measure hm hq.aemeasurable, integral_map hq.aemeasurable hm]
      change (Integrable (fun x => ℓ (P f g (q x))) ν ∧
        (∫ x, ℓ (P f g (q x)) ∂ν) = ℓ (J f g)) ↔ _
      simp only [hP]
    constructor
    · intro h ℓ
      exact (hscalar ℓ.val).mp (h ⟨ℓ.val, (smoothDual_leviTensor_iff T (s := s) ℓ.val).mpr ℓ.prop⟩)
    · intro h ℓ
      exact (hscalar ℓ.val).mpr (h ⟨ℓ.val, (smoothDual_leviTensor_iff T (s := s) ℓ.val).mp ℓ.prop⟩)
  constructor
  · intro h f g
    apply (hTest f g).mp
    have H := h f (w⁻¹ * g)
    change SmoothWeakIntegral.HasIntegral E (Measure.map q ν) (P f g) (J f (w * (w⁻¹ * g))) at H
    rwa [mul_inv_cancel_left] at H
  · intro h f g
    have H := (hTest f (w * g)).mpr (h f (w * g))
    unfold P at H
    rwa [show w⁻¹ * (w * g) = g by group] at H

end Langlands.NormalizedIntertwining
