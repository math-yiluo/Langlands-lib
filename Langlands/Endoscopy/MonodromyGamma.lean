import Langlands.Endoscopy.MonodromyPairing
import Langlands.Endoscopy.SpectralEuler
import Langlands.LocalFactor.WeilDeligneCorrectionStatement
import Langlands.LocalFactor.CommonClosureGammaAnalytic

/-! # The ordinary gamma germ and the underlying Weil representation -/

noncomputable section
open Filter Topology
open Langlands.LocalFactor Langlands.LocalFactor.WeilDeligne
namespace Langlands.Endoscopy.LocalFactor

universe u v

private theorem subgroupNA {G : Type u} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] (S : Subgroup G) : NonarchimedeanGroup S := by
  refine { is_nonarchimedean := ?_ }
  intro U hU
  rw [nhds_subtype_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
  obtain ⟨K, hKV⟩ := NonarchimedeanGroup.is_nonarchimedean V hV
  exact ⟨K.comap S.subtype continuous_subtype_val, (Set.preimage_mono hKV).trans hVU⟩

open CommonClosure CommonClosureSpectral CommonClosureWeilDeligne CommonClosureGammaAnalytic
open Weil.Local VirtualRepresentation
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

theorem finiteInertia (A : Pair.{u,v} F E) (hA : A.toFiniteRepresentation.IsContinuous) :
    (Set.range (A.representation.comp (inertia F E).subtype)).Finite := by
  let I : OpenSubgroup (weilSubgroup F E) :=
    ⟨inertia F E, (localInertia_isOpen F).preimage continuous_subtype_val⟩
  have hc := Subgroup.isClosed_of_isOpen (weilSubgroup F E) (weilSubgroup_open F E)
  have hc' : IsClosedEmbedding (Subtype.val : weilSubgroup F E → localWeilGroup F) :=
    IsClosedEmbedding.subtypeVal hc
  let : CompactSpace I := isCompact_iff_compactSpace.mp
    (hc'.isCompact_preimage (localInertia_isCompact F))
  let := localWeilGroup_nonarchimedean F
  let := subgroupNA (weilSubgroup F E)
  let : NonarchimedeanGroup I := subgroupNA (inertia F E)
  have h := (Weil.bundledRepresentationContinuity_iff.mpr Weil.representationContinuity)
    (weilSubgroup F E) I A.toFiniteRepresentation
  exact (h.2.2.2.2.mp (h.2.2.1.mp hA)).1

theorem norm_inertia (i : inertia F E) : normCharacter F E i = 1 := by
  apply Units.ext
  have h : baseDegree F E i = 1 := i.property
  rw [CommonClosureWeilDeligne.normCharacter_apply, h]
  simp

theorem card_gt_one : 1 < residueCardinality F E := by
  unfold residueCardinality
  exact_mod_cast (fieldData F E).residueCardinality_gt_one

theorem quotient_reflected (A : Pair.{u,v} F E) (hA : A.toFiniteRepresentation.IsContinuous)
    (Φ : GeometricFrobenius F E) (s : ℂ) :
    spectralDenominator (quotientOperator A (inertia F E) Φ.val)
      (residueCardinality F E) (residueCardinality_pos F E) s =
    (quotientValue F E A Φ s : ℂ) * spectralDenominator
      (quotientOperator A.dual (inertia F E) Φ.val)
      (residueCardinality F E) (residueCardinality_pos F E) (1 - s) := by
  simp only [spectralDenominator, quotientValue, spectralParameter_one_sub, Units.val_mul, Units.val_inv_eq_inv_val,
    coe_reflectionScale, div_eq_mul_inv]
  have hn : ((normCharacter F E).toMonoidHom Φ.val : ℂ) = (residueCardinality F E : ℂ)⁻¹ := by
    change (normCharacter F E Φ.val : ℂ) = _
    rw [Φ.property, Units.val_inv_eq_inv_val]
    simp [residueCardinality, residueCardinalityUnit, cardinalityUnit]
  rw [← hn]
  exact quotient_euler_reflection A _ (norm_inertia F E) (finiteInertia F E A hA) _ _

variable (e : ReciprocityFamily F) (ε : NonabelianSystem.Assignment.{u,v} F)
  (hε : NonabelianSystem.IsSystem F e ε) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

/-- Ordinary gamma expression on the underlying Weil representation. -/
def underlyingGamma (A : Pair.{u,v} F E) (hA : A.toFiniteRepresentation.IsContinuous)
    (Φ : GeometricFrobenius F E) : ℂ → ℂ :=
  operatorSpectralGamma (inertiaOperator A (inertia F E) Φ.val)
    (inertiaOperator A.dual (inertia F E) Φ.val)
    (residueCardinality F E) (residueCardinality_pos F E)
    (fun s => (conditionalDeligneValue F e ε hε E ψ μ (underlyingClass F E A hA) s : ℂ))

private theorem spectral_factorization (hc : WDCorrectionSubquotientStatement.{0,u,max u v})
    (A : Pair.{u,v} F E) (Φ : GeometricFrobenius F E) (s : ℂ) :
    spectralDenominator (inertiaOperator A (inertia F E) Φ.val)
      (residueCardinality F E) (residueCardinality_pos F E) s =
    spectralDenominator (kernelOperator A (inertia F E) Φ.val)
      (residueCardinality F E) (residueCardinality_pos F E) s *
    spectralDenominator (quotientOperator A (inertia F E) Φ.val)
      (residueCardinality F E) (residueCardinality_pos F E) s := by
  simp only [spectralDenominator, (hc ℂ _ _ (inertia F E) Φ.val A).1, Polynomial.eval_mul]

/-- For every center, the common quotient factor is nonzero off the center
in some neighbourhood. No assignment at a pole enters the equality. -/
theorem gammaExpression_eq_underlyingGamma
    (hc : WDCorrectionSubquotientStatement.{0,u,max u v})
    (A : Pair.{u,v} F E) (hA : A.toFiniteRepresentation.IsContinuous)
    (Φ : GeometricFrobenius F E) (z : ℂ) :
    gammaExpression F e ε hε E ψ μ A hA Φ =ᶠ[𝓝[≠] z]
      underlyingGamma F E e ε hε ψ μ A hA Φ := by
  have ht : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] z) (𝓝[≠] (1 - z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (tendsto_const_nhds (x := (1 : ℂ))).sub
        (show Tendsto (fun s : ℂ => s) (𝓝[≠] z) (𝓝 z) from
          tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 1 - s ≠ 1 - z
      simpa using (show s ≠ z from hs)
  filter_upwards [ht.eventually ((spectralReciprocal (quotientOperator A.dual (inertia F E) Φ.val)
    _ (card_gt_one F E)).denominator_eventually_ne_zero (1 - z))] with s hs
  change spectralDenominator (quotientOperator A.dual (inertia F E) Φ.val)
    (residueCardinality F E) (residueCardinality_pos F E) (1 - s) ≠ 0 at hs
  simp only [gammaExpression, underlyingGamma, spectralGammaExpression, operatorSpectralGamma,
    conditionalEpsilonValue, Units.val_mul, spectral_factorization F E hc A Φ,
    spectral_factorization F E hc A.dual Φ, quotient_reflected F E A hA Φ]
  rw [← mul_assoc, ← mul_assoc, mul_div_mul_right _ _ hs]
  ring

private theorem spectral_eq_of_equiv {G : Type u} [Group G]
    {A B : FiniteRepresentation.{0,u,v} ℂ G} (f : FiniteRepresentation.Equiv A B)
    (g : G) (q : ℝ) (hq : 0 < q) :
    spectralDenominator (A.representation g) q hq =
      spectralDenominator (B.representation g) q hq := by
  have h := eulerPolynomial_conj f.toLinearEquiv (A.representation g)
  rw [Representation.Equiv.conj_apply_self] at h
  funext s
  simp only [spectralDenominator, h]

theorem underlyingGamma_eq_of_equiv {A B : Pair.{u,v} F E}
    (hA : A.toFiniteRepresentation.IsContinuous) (hB : B.toFiniteRepresentation.IsContinuous)
    (f : FiniteRepresentation.Equiv A.toFiniteRepresentation B.toFiniteRepresentation)
    (Φ : GeometricFrobenius F E) :
    underlyingGamma F E e ε hε ψ μ A hA Φ = underlyingGamma F E e ε hε ψ μ B hB Φ := by
  have hv : underlyingClass F E A hA = underlyingClass F E B hB :=
    ExactGrothendieckGroup.ofRepresentation_eq_of_equiv _ f
  have ha := spectral_eq_of_equiv (FiniteRepresentation.invariantsEquiv (inertia F E) f)
    Φ.val (residueCardinality F E) (residueCardinality_pos F E)
  have hd := spectral_eq_of_equiv (FiniteRepresentation.invariantsEquiv (inertia F E)
    (FiniteRepresentation.dualEquiv f).symm) Φ.val (residueCardinality F E) (residueCardinality_pos F E)
  unfold underlyingGamma operatorSpectralGamma
  change spectralDenominator (inertiaOperator A.dual (inertia F E) Φ.val)
    (residueCardinality F E) (residueCardinality_pos F E) =
    spectralDenominator (inertiaOperator B.dual (inertia F E) Φ.val)
      (residueCardinality F E) (residueCardinality_pos F E) at hd
  rw [hv, ha, hd]

/-- Isomorphism is required only on the underlying Weil representations. -/
theorem gammaExpression_eq_of_underlyingEquiv
    (hc : WDCorrectionSubquotientStatement.{0,u,max u v}) {A B : Pair.{u,v} F E}
    (hA : A.toFiniteRepresentation.IsContinuous) (hB : B.toFiniteRepresentation.IsContinuous)
    (f : FiniteRepresentation.Equiv A.toFiniteRepresentation B.toFiniteRepresentation)
    (Φ : GeometricFrobenius F E) (z : ℂ) :
    gammaExpression F e ε hε E ψ μ A hA Φ =ᶠ[𝓝[≠] z]
      gammaExpression F e ε hε E ψ μ B hB Φ := by
  apply (gammaExpression_eq_underlyingGamma F E e ε hε ψ μ hc A hA Φ z).trans
  rw [underlyingGamma_eq_of_equiv F E e ε hε ψ μ hA hB f]
  exact (gammaExpression_eq_underlyingGamma F E e ε hε ψ μ hc B hB Φ z).symm

end Langlands.Endoscopy.LocalFactor
