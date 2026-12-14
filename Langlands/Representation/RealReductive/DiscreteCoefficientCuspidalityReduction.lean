import Langlands.Representation.RealReductive.InverseCoefficientEstimates
import Langlands.Representation.RealReductive.CoefficientAsymptoticsInputs
import Langlands.Representation.RealReductive.ConstantTermXiEstimate
import Langlands.Representation.RealReductive.DiscreteCoefficientCuspidalityReductionStatement
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.RegularizedMeasureOrbitalReductionProof
import Langlands.Representation.RealReductive.NilradicalConjugationVanishing
import Langlands.Representation.RealReductive.ParabolicLineEstimates

/-! # Inverse coefficients of discrete series as cusp forms -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Analysis
open scoped InnerProductSpace ContDiff ENNReal Manifold ComplexConjugate

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : HilbertRepresentation.{v,w} G}

/-- In a full group the regular element belongs to the split zero part. It cannot
vanish in the presence of a positive root space. -/
theorem ParabolicPair.exists_ne_zero_splitZeroPart_of_nilradical_ne_bot
    (P : ParabolicPair R) (hG : R.zeroGroup = ⊤) (hN : P.nilradical ≠ ⊥) :
    ∃ H : P.splitZeroPart, H ≠ 0 := by
  have h : P.regularElement ∈ P.splitZeroPart := by
    rw [P.mem_splitZeroPart]
    intro t
    rw [hG]
    exact Subgroup.mem_top _
  refine ⟨⟨P.regularElement, h⟩, fun he => hN (eq_bot_iff.mpr ?_)⟩
  have he' : P.regularElement = 0 := congrArg Subtype.val he
  refine iSup_le fun α => iSup_le fun hα => ?_
  exact False.elim (by simpa [he'] using hα.2)

open RealReductiveGroup

private theorem translated_vanishing
    (hCT : ∀ P : ParabolicPair R, P.CentrallyFiniteFunctionConstantTermStatement)
    (hI : R.IsInnerType) (hG : R.zeroGroup = ⊤) {d : R.IwasawaCoordinates} {f : G → ℂ}
    (hZ : IsEnvelopingCenterFiniteFunction R f) (hD : RapidXiDecay d (fun g => f g))
    (P : ParabolicPair R) (hN : P.nilradical ≠ ⊥) (a b : G)
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (ν : Measure P.nilradicalSubgroup) [ν.IsHaarMeasure] :
    Integrable (fun n : P.nilradicalSubgroup => f (a * (n : G) * b)) ν ∧
    (∫ n : P.nilradicalSubgroup, f (a * (n : G) * b) ∂ν) = 0 := by
  obtain ⟨H, hH⟩ := P.exists_ne_zero_splitZeroPart_of_nilradical_ne_bot hG hN
  have ht : RapidXiDecay d (fun g => f (a * (g : G) * b)) := by
    intro r _
    obtain ⟨B,hB,h⟩ := hD.compact_bound hI r (isCompact_singleton (x := a))
      (isCompact_singleton (x := b))
    exact ⟨B,hB,fun g => h g ⟨a * (g : G) * b, hG.ge (Subgroup.mem_top _)⟩
      (Set.mem_singleton _) (Set.mem_singleton _) rfl⟩
  have he (n : P.nilradicalSubgroup) : (P.nilradicalTranslate 1 0 n : G) = (n : G) := by
    change (n : G) * 1 * R.exp 0 = (n : G)
    simp
  simpa only [he] using hCT P constantTermXiEstimate hI d ν _ (hZ.translate hI a b) ht H hH 1 0

/-- The order-zero estimate and the constant term theorem imply cuspidality of
all inverse coefficients of compact-finite vectors. -/
theorem discreteCoefficientCuspidalityReduction (R : RealReductiveGroup 𝔸 G) :
    DiscreteCoefficientCuspidalityReductionStatement.{u,v,w} R := by
  intro hDecay hCT hI hG _ _ μ hμ π hirr hds x hx y hy
  obtain ⟨d⟩ := R.nonempty_iwasawaCoordinates
  let χ : R.splitComponent →* ℂˣ := 1
  have hscal (a : R.splitComponent) (z : π.Space) : π.action (a : G) z = (χ a : ℂ) • z := by
    simp [χ, R.splitComponent_coe_eq_one hG hI a]
  obtain ⟨ρ, dπ, hHC, hinf⟩ := discreteSeriesInfinitesimalCharacterReduction R
    irreducibleAdmissibleCharacters hI μ hμ π ⟨hirr, hds, χ, continuous_const, hscal⟩
  have hadm := isAdmissibleLC_of_isUnitaryOnZeroGroup R hI π hirr hds.1 χ hscal
  have he := harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm
  have hx' : x ∈ harishChandraSpace R π.toFrechet := he.symm ▸ hx
  have hy' : y ∈ harishChandraSpace R π.toFrechet := he.symm ▸ hy
  have hK (k : R.maximalCompact) (a b : π.Space) :
      ⟪π.action (k : G) a, π.action (k : G) b⟫_ℂ = ⟪a, b⟫_ℂ :=
    hds.1 ⟨k, R.maximalCompact_le_zeroGroup k.2⟩ a b
  have hν (a : π.Space) (ha : a ∈ harishChandraSpace R π.toFrechet)
      (b : π.Space) (hb : b ∈ harishChandraSpace R π.toFrechet) :=
    hDecay hI d μ hμ π hK dπ hHC.2.1 a ha.1 b hb
      (isEnvelopingCenterFinite_of_hasInfinitesimalCharacter R dπ hinf _)
      (hds.2 a ha.1 b hb.1)
  refine ⟨hG, ⟨d, schwartzSpace_inverseCoefficient_of_decay hI hds.1 d hν hx' hy'⟩, ?_⟩
  let f (g : G) := ⟪y, π.action g x⟫_ℂ
  have hZ : IsEnvelopingCenterFiniteFunction R f :=
    isEnvelopingCenterFiniteFunction_coefficient π.toFrechet dπ hHC.2.1
      (innerSL ℂ y : StrongDual ℂ π.Space) ⟨x, hx'⟩
      (isEnvelopingCenterFinite_of_hasInfinitesimalCharacter R dπ hinf _)
  have hD : RapidXiDecay d (fun g => f g) := by
    intro r hr
    exact ⟨_, ENNReal.toReal_nonneg, HarishChandraSchwartz.norm_le_of_nu
      (fun g : R.zeroGroup => sphericalXi_pos d (g : G)) (fun g => R.cartanLength_nonneg (g : G))
      (hν y hy' x hx' r hr).ne⟩
  intro P hN a b _ _ ν hνN
  obtain ⟨hi, hv⟩ := translated_vanishing hCT hI hG hZ hD P hN a b ν
  have hconj (g : G) : ⟪x, π.action g⁻¹ y⟫_ℂ = Complex.conjCLE (f g) :=
    inverseCoefficient_eq_conj hds.1 x y ⟨g, by rw [hG]; exact Subgroup.mem_top _⟩
  simp only [hconj]
  refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hi, ?_⟩
  rw [Complex.conjCLE.integral_comp_comm, hv, map_zero]

end Langlands.RealReductive
