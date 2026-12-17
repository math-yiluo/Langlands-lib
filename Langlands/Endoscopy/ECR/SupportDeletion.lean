import Langlands.Representation.Aubert.SegmentPolynomialComparisonProof
import Langlands.Representation.Aubert.LanglandsHeadDuality

/-! # Extraction of one cuspidal support degree from the total derivative -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open Aubert Aubert.SegmentEndDerivation Aubert.SupportGrading Aubert.LanglandsHeadDuality
open PadicField.TopologicalData MvPolynomial
universe v w

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{v} p) (T : E.TopologicalData)
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier _ T.topology)
    (hx : BinaryProductExactnessStatement.{v,w} E T) (hl : GradedInductionRingLawsStatement E T hx)

local notation "φ" => segmentPolynomialEvaluation E T hx hl
local notation "S" => segmentSpecialPolynomialEvaluation E T hx hl
local notation "D" => gradedDerivativeRingHom E T ψ hx hl
local notation "Λ" => expansion E T hx hl D

/-- Select precisely the loss of the support of a single supercuspidal datum. -/
def supportDeletion (ρ : T.CuspidalDatum.{max v w,v}) : letI := T.topology
    Module.End ℤ (GradedGrothendieckGroup.{v,w} E T) := by
  letI := T.topology
  letI := gradedInductionRing E T hx hl
  let f : GradedGrothendieckGroup.{v,w} E T →+ GradedGrothendieckGroup.{v,w} E T :=
    { toFun := fun x => (Λ x).coeff (Finsupp.single ρ 1)
      map_zero' := by simp
      map_add' := by intros; rw [map_add, AddMonoidAlgebra.coeff_add]; rfl }
  exact f.toIntLinearMap

local notation "δ" => supportDeletion E T ψ hx hl

theorem expansion_X (Γ : T.Segment.{max v w,v}) : letI := T.topology
    letI := gradedInductionRing E T hx hl
    Λ (φ (X Γ)) = AddMonoidAlgebra.single 0 (φ (X Γ)) +
      AddMonoidAlgebra.single (Finsupp.single Γ.last 1) (φ (endTail Γ)) := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  have hX : ∀ Δ : T.Segment.{max v w,v}, φ (X Δ) = gradedSegmentSocle E T Δ :=
    fun Δ => MvPolynomial.eval₂Hom_X' _ _ _
  rw [hX]
  by_cases h : 1 < Γ.length
  · rw [endTail_of_one_lt h, hX]
    refine expansion_segmentSocle E T hx hl D Γ _
      (supportDegree T (Γ.dropLastNonempty h).cuspidalContent)
      (gradedDerivative_segmentSocle_of_two_le E T ψ Γ h) ?_ ?_
    · rw [supportTwist_segmentSocle, neg_smul, one_smul]
    · rw [cuspidalContent_dropLastNonempty Γ h, supportDegree_add, supportDegree_singleton]
  · have h1 : Γ.length = 1 := by have := Γ.length_pos; omega
    rw [endTail_of_length_eq_one h1, map_one]
    refine expansion_segmentSocle E T hx hl D Γ _ 0
      (gradedDerivative_segmentSocle_of_length_eq_one E T ψ Γ h1) ?_ ?_
    · rw [neg_zero, map_one, AddMonoidAlgebra.one_def]
    · rw [cuspidalContent_of_length_eq_one Γ h1, supportDegree_singleton, zero_add]

/-- The coefficient of a single support loss is the endpoint derivation in
socle coordinates, even on products of arbitrary length. -/
theorem supportDeletion_socle (ρ : T.CuspidalDatum.{max v w,v})
    (x : MvPolynomial T.Segment.{max v w,v} ℤ) : letI := T.topology
    δ ρ (φ x) = φ (endDerivation ρ x) := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  let A := GradedGrothendieckGroup.{v,w} E T
  let Φ : AddMonoidAlgebra (MvPolynomial T.Segment.{max v w,v} ℤ) (T.CuspidalDatum.{max v w,v} →₀ ℕ) →+*
      AddMonoidAlgebra A (T.CuspidalDatum.{max v w,v} →₀ ℤ) :=
    (AddMonoidAlgebra.mapDomainRingHom A cuspidalMonoidInclusion).comp
      (AddMonoidAlgebra.mapRingHom _ φ)
  have hΦ : Φ.comp endExpansion = (Λ).comp φ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun Γ => ?_)
    · simp only [eq_intCast (C : ℤ →+* MvPolynomial T.Segment.{max v w,v} ℤ) a,
        map_intCast]
    · simp only [RingHom.comp_apply]
      rw [endExpansion_X, expansion_X, map_add]
      simp [Φ, AddMonoidAlgebra.mapRingHom_single, cuspidalMonoidInclusion_single]
  have he : Φ (endExpansion x) = Λ (φ x) := DFunLike.congr_fun hΦ x
  change (Λ (φ x)).coeff (Finsupp.single ρ 1) = _
  rw [← he, ← show cuspidalMonoidInclusion (Finsupp.single ρ 1) = Finsupp.single ρ 1 by
    rw [cuspidalMonoidInclusion_single,Nat.cast_one]]
  simp only [Φ, RingHom.comp_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.coeff_mapDomain]
  rw [Finsupp.mapDomain_apply_of_injective cuspidalMonoidInclusion_injective,
    AddMonoidAlgebra.coeff_mapRingHom, (coeff_endExpansion x).2 ρ]

theorem supportDeletion_mul (ρ : T.CuspidalDatum.{max v w,v})
    (x y : GradedGrothendieckGroup.{v,w} E T) : letI := T.topology
    letI := gradedInductionRing E T hx hl
    δ ρ (x*y) = x * δ ρ y + y * δ ρ x := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  have hu : Function.Surjective φ := (segmentPolynomialComparison E T hx hl).2
  obtain ⟨a,rfl⟩ := hu x
  obtain ⟨b,rfl⟩ := hu y
  rw [← map_mul, supportDeletion_socle, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    map_add,map_mul,map_mul,supportDeletion_socle,supportDeletion_socle]

local notation "t" => gradedAdjustedOperator E T

/-- Conjugating by the adjusted Aubert involution exchanges the two segment bases. -/
def dualDeletion (ρ : T.CuspidalDatum.{max v w,v}) : letI := T.topology
    Module.End ℤ (GradedGrothendieckGroup.{v,w} E T) :=
  letI := T.topology
  (t).comp ((δ ρ).comp (t))

theorem adjusted_socle_polynomial (x : MvPolynomial T.Segment.{max v w,v} ℤ) :
    letI := T.topology
    t (φ x) = S x := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  have he : (adjustedRingHom E T hx hl).comp φ = S := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun Γ => ?_)
    · rw [eq_intCast (C : ℤ →+* MvPolynomial T.Segment.{max v w,v} ℤ) a,map_intCast,map_intCast]
    · rw [RingHom.comp_apply,adjustedRingHom_apply,
        show φ (X Γ) = gradedSegmentSocle E T Γ from MvPolynomial.eval₂Hom_X' _ _ _,
        show S (X Γ) = gradedSegmentSpecial E T Γ from MvPolynomial.eval₂Hom_X' _ _ _]
      exact adjustedSegmentExchange E T Γ
  exact DFunLike.congr_fun he x

theorem special_bijective : letI := T.topology
    Function.Bijective S := by
  let := T.topology
  have hs : S = (t) ∘ (φ : MvPolynomial T.Segment.{max v w,v} ℤ → GradedGrothendieckGroup.{v,w} E T) := by
    funext x
    exact (adjusted_socle_polynomial E T hx hl x).symm
  rw [hs]
  exact (Function.Involutive.bijective (adjustedInvolutivity E T)).comp
    (segmentPolynomialComparison E T hx hl)

theorem dualDeletion_special (ρ : T.CuspidalDatum.{max v w,v})
    (x : MvPolynomial T.Segment.{max v w,v} ℤ) : letI := T.topology
    dualDeletion E T ψ hx hl ρ (S x) = S (endDerivation ρ x) := by
  let := T.topology
  change t (δ ρ (t (S x))) = _
  rw [← adjusted_socle_polynomial, adjustedInvolutivity E T (φ x), supportDeletion_socle,
    adjusted_socle_polynomial]

theorem dualDeletion_mul (ρ : T.CuspidalDatum.{max v w,v})
    (x y : GradedGrothendieckGroup.{v,w} E T) : letI := T.topology
    letI := gradedInductionRing E T hx hl
    dualDeletion E T ψ hx hl ρ (x*y) =
      x * dualDeletion E T ψ hx hl ρ y + y * dualDeletion E T ψ hx hl ρ x := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  obtain ⟨a,rfl⟩ := (special_bijective E T hx hl).2 x
  obtain ⟨b,rfl⟩ := (special_bijective E T hx hl).2 y
  rw [← map_mul, dualDeletion_special, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    map_add,map_mul,map_mul,dualDeletion_special,dualDeletion_special]

/-- Extracting the single degree removes dependence on the additive character. -/
theorem supportDeletion_independent (ψ' : @HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier _ T.topology)
    (ρ : T.CuspidalDatum.{max v w,v}) : letI := T.topology
    δ ρ = supportDeletion E T ψ' hx hl ρ := by
  let := T.topology
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (segmentPolynomialComparison E T hx hl).2 x
  rw [supportDeletion_socle,supportDeletion_socle]

/-- The common kernel of dual deletions consists of constants. -/
theorem constant_of_dualDeletion_zero (x : GradedGrothendieckGroup.{v,w} E T) :
    letI := T.topology
    (∀ ρ, dualDeletion E T ψ hx hl ρ x = 0) → ∃ a : ℤ, x = a • gradedUnit E T := by
  let := T.topology
  let := gradedInductionRing E T hx hl
  obtain ⟨q,rfl⟩ := (special_bijective E T hx hl).2 x
  intro h
  have he : ∀ ρ, endDerivation ρ q = 0 := by
    intro ρ
    apply (special_bijective E T hx hl).1
    rw [← dualDeletion_special E T ψ, h, map_zero]
  refine ⟨q.coeff 0, ?_⟩
  conv_lhs => rw [eq_C_of_endDerivation_eq_zero q he]
  rw [eq_intCast (C : ℤ →+* MvPolynomial T.Segment.{max v w,v} ℤ), map_intCast,
    zsmul_eq_mul, show gradedUnit E T = (1 : GradedGrothendieckGroup.{v,w} E T) from rfl, mul_one]

end Langlands.Endoscopy.ECR.SymmetricBlocks
