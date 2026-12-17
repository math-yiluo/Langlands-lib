import Langlands.Endoscopy.ECR.LeviDerivative
import Langlands.Representation.Classification.SupercuspidalSupportSingleton

/-! # The right block description of support deletion -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open CategoryTheory Aubert Aubert.SupportGrading Parabolic GeneralLinear Classification
open SmoothRep SmoothRep.FiniteLengthGrothendieckGroup SmoothRep.IrreducibleGrothendieckProof
open SmoothRep.IrreducibleOperator VirtualRepresentation
open scoped Classical
universe v w u

/-- Two maps agree on the class of a finite-length object as soon as they agree
on the actual irreducible subquotients of that object. -/
theorem agree_on_constituents {G : Type v} [Group G] [TopologicalSpace G]
    {M : Type u} [AddCommGroup M] [Module ℤ M]
    (f g : SmoothRep.FiniteLengthGrothendieckGroup.{0,v,w} ℂ G →ₗ[ℤ] M)
    (A : SmoothRep.{0,v,w} ℂ G) (hA : A.HasFiniteLength)
    (h : ∀ (D : SmoothRep.{0,v,w} ℂ G), D.IsIrreducible → IsSubquotient D A →
      ∀ hL, f (ofRepresentation D hL) = g (ofRepresentation D hL)) :
    f (ofRepresentation A hA) = g (ofRepresentation A hA) := by
  have he : realizeIrreducibles ℂ G (compositionFactors ⟨A,hA⟩) = ofRepresentation A hA := by
    rw [← factorMap_ofRepresentation A hA]
    exact LinearMap.congr_fun realize_comp_factorMap _
  rw [← he,← Finsupp.sum_single (compositionFactors ⟨A,hA⟩),map_finsuppSum,
    map_finsuppSum,map_finsuppSum]
  refine Finsupp.sum_congr fun c hc => ?_
  obtain ⟨D,hD,rfl⟩ := IrreducibleIsoClass.exists_eq c
  have hs := (mem_support_compositionFactors_iff_isSubquotient ⟨A,hA⟩ D hD).mp hc
  have hz (z : ℤ) : Finsupp.single (irreducibleIsoClass D hD) z =
      z • generator (irreducibleIsoClass D hD) := by simp [generator]
  rw [hz,map_zsmul,realizeIrreducibles_generator_irreducibleIsoClass D hD
    (hasFiniteLength_of_isIrreducible hD),map_zsmul,map_zsmul,h D hD hs]

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier _ T.topology)
    (hx : BinaryProductExactnessStatement.{v,w} E T) (hl : GradedInductionRingLawsStatement E T hx)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ρ : T.CuspidalDatum.{max v w,v})

local notation "C" => Shahidi.twoBlocks a b ha hb
local notation "ι" => gradedInclusion E T
local notation "J" => normalizedJacquetK0 E T C
local notation "P" => leviDerivative T ψ ha hb

/-- The map on the exact group induced by Whittaker coinvariants on the second block. -/
def leviDerivativeK0 : letI := T.topology
    (C).FiniteLengthGrothendieckGroup.{w,v} E.Carrier →ₗ[ℤ]
      GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} a E.Carrier :=
  letI := T.topology
  SmoothRep.FiniteLengthGrothendieckGroup.map P (leviDerivative_finite T ψ ha hb)
    (leviDerivative_exact T ψ ha hb)

local notation "Q" => leviDerivativeK0 T ψ ha hb

set_option maxHeartbeats 550000 in
theorem derivativeComponent_jacquet : letI := T.topology
    ∀ x : GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} (a+b) E.Carrier,
      derivativeComponent E T ψ (a+b) b x = ι a (Q (J x)) := by
  let := T.topology
  intro x
  induction x using induction_irreducible (T := T) with
  | h0 => simp
  | hadd x y f g => simp only [map_add,f,g]
  | hneg x f => simp only [map_neg,f]
  | hirr A hA =>
    have hL := hasFiniteLength_of_isIrreducible hA
    have hJ := normalizedJacquetK0_hasFiniteLength E T C A hL
    obtain ⟨j⟩ := Derivative.partialDerivativeJacquetComparison E T ψ a b ha hb
    let V := (Derivative.generalLinearDerivative T ψ (a+b) b (Nat.le_add_left b a)).obj A
    have hV : V.HasFiniteLength := generalLinearDerivative_preservesFiniteLength E T ψ _ _ _ A hL
    have hQ := leviDerivative_finite T ψ ha hb _ hJ
    have hV' : ((Derivative.generalLinearRankCast T (Nat.add_sub_cancel a b)).obj V).HasFiniteLength :=
      hasFiniteLength_of_iso (j.app A).symm hQ
    rw [derivativeComponent_of_le E T ψ (Nat.le_add_left b a),
      normalizedJacquetK0_finiteLengthClass E T C A hL hJ,finiteLengthClass,
      BlockShape.finiteLengthClass,derivativeK0_ofRepresentation,leviDerivativeK0,map_ofRepresentation,
      ← gradedInclusion_generalLinearRankCast E T (Nat.add_sub_cancel a b) V hV hV']
    exact congrArg (ι a) (ofRepresentation_eq_of_equiv hV' hQ (equivOfIso (j.app A)))

variable (R : letI := T.topology
    (Shahidi.twoBlocks a b ha hb).FiniteLengthGrothendieckGroup.{w,v} E.Carrier →ₗ[ℤ]
      GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} a E.Carrier)

/-- Tensor rule for projecting onto a single supercuspidal support on the right. -/
def RightBlockRule : Prop :=
  letI := T.topology
  ∀ (X : SmoothRep.{0,v,max v w} ℂ (GeneralLinear a E.Carrier))
    (Y : SmoothRep.{0,v,max v w} ℂ (GeneralLinear b E.Carrier)),
    X.IsIrreducible → Y.IsIrreducible → X.IsAdmissible → Y.IsAdmissible →
    let W := FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X Y)
    W.IsIrreducible → ∀ hW hX, R (ofRepresentation W hW) =
      if T.supercuspidalSupport Y = {ρ} then ofRepresentation X hX else 0

local notation "L" => lossPart E T hx hl

set_option maxHeartbeats 600000 in
theorem RightBlockRule.constituent (hr : RightBlockRule T ha hb ρ R) : letI := T.topology
    ∀ (Z : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (a+b) E.Carrier)), Z.IsIrreducible →
    ∀ W : SmoothRep.{0,v,max v w} ℂ ((C).Levi E.Carrier), W.IsIrreducible →
      IsSubquotient W ((T.normalizedJacquetFunctor C).obj Z) → ∀ hW,
      L (supportDegree T (T.supercuspidalSupport Z)) ρ (ι a (Q (ofRepresentation W hW))) =
        ι a (R (ofRepresentation W hW)) := by
  let := T.topology
  intro Z hZ W hW hs hL
  obtain ⟨X,Y,hX,hY,hXa,hYa,⟨i⟩⟩ := leviPair_exists T ha hb W hW
  let U := FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X Y)
  have hU : U.IsIrreducible := (Weil.IsomorphismInvariance.irreducible_iff (equivOfIso i)).mp hW
  have hu : U.HasFiniteLength := hasFiniteLength_of_iso i hL
  have hxl := hasFiniteLength_of_isIrreducible hX
  have hp : CutPair T ha hb Z X Y := IsSubquotient.of_iso_left i hs
  rw [ofRepresentation_eq_of_equiv hL hu (equivOfIso i), hr X Y hX hY hXa hYa hU hu hxl,
    leviDerivativeK0,map_ofRepresentation]
  have hv := leviDerivative_finite T ψ ha hb U hu
  rcases leviDerivative_tensor_cases T ψ ha hb X Y hY hYa with f | h
  · rw [ofRepresentation_eq_of_equiv hv hxl (equivOfIso f.some),apply_ite (ι a),map_zero]
    exact hp.lossPart_eq T ha hb hx hl ρ hZ hX hY hxl
  · have hne : T.supercuspidalSupport Y ≠ {ρ} := by
      intro hy
      have ht := isSupercuspidalSupport_supercuspidalSupport' Y hY
      rw [hy] at ht
      exact h.2 (T.isSupercuspidal_of_isSupercuspidalSupport_singleton ht)
    have : Subsingleton ((P).obj U).obj := h.1
    rw [ite_eq_right hne,ofRepresentation_eq_zero_of_subsingleton _ hv,map_zero,map_zero]

theorem RightBlockRule.apply (hr : RightBlockRule T ha hb ρ R) (hρ : ρ.rank = b) :
    letI := T.topology
    ∀ x, supportDeletion E T ψ hx hl ρ (ι (a+b) x) = ι a (R (J x)) := by
  let := T.topology
  intro x
  induction x using induction_irreducible (T := T) with
  | h0 => simp
  | hadd x y f g => simp only [map_add,f,g]
  | hneg x f => simp only [map_neg,f]
  | hirr Z hZ =>
    have hL := hasFiniteLength_of_isIrreducible hZ
    have hJ := normalizedJacquetK0_hasFiniteLength E T C Z hL
    rw [supportDeletion_irreducible E T ψ hx hl ρ Z hZ,hρ,derivativeComponent_jacquet T ψ ha hb,
      normalizedJacquetK0_finiteLengthClass E T C Z hL hJ]
    have he := agree_on_constituents (G := (C).Levi E.Carrier)
      (M := GradedGrothendieckGroup.{v,w} E T)
      ((L (supportDegree T (T.supercuspidalSupport Z)) ρ).comp ((ι a).comp Q)) ((ι a).comp R)
      _ hJ (hr.constituent T ψ hx hl ha hb ρ R Z hZ)
    exact he

end Langlands.Endoscopy.ECR.SymmetricBlocks
