import Langlands.Endoscopy.ECR.JacquetSupport
import Langlands.Representation.Classification.TwoSupercuspidalTopDerivatives
import Langlands.Representation.Whittaker.PadicCharacterIndependence
import Langlands.Representation.Smooth.FiniteLengthInduction
import Langlands.Representation.CuspidalSupport.LeviAdmissibleFactorizationProof
import Langlands.Representation.CuspidalSupport.IrreducibleLeviAdmissibilityProof
import Langlands.Representation.Derivative.RestrictionBridge

/-! # The partial derivative on a positive two-block Levi -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open CategoryTheory GeneralLinear SmoothRep Langlands.Derivative Langlands.Derivative.Partial Classification
open Classification.TwoSupercuspidalPartialDerivatives
open scoped TensorProduct
universe v w

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier _ T.topology)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)

local notation "C" => Shahidi.twoBlocks a b ha hb
local notation "e" => Shahidi.twoBlockLeviContinuousEquiv ha hb E.Carrier

/-- Whittaker coinvariants on the second block, viewed as a functor from the actual Levi. -/
def leviDerivative : letI := T.topology
    SmoothRep.{0,v,w} ℂ ((C).Levi E.Carrier) ⥤ SmoothRep.{0,v,w} ℂ (GeneralLinear a E.Carrier) :=
  letI := T.topology
  Mirabolic.continuousPullbackFunctor (e).symm.toMonoidHom (e).symm.continuous ⋙
    partialDerivative T ψ a b

private theorem partial_compact (a b : ℕ) : letI := T.topology
    Jacquet.Localization.IsLimitOfCompactSubgroups (unipotent E.Carrier a b) := by
  let := T.topology
  intro S hS
  have hp : Continuous (second E.Carrier a b) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hi : Continuous (includeUnipotent E.Carrier a b) :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  obtain ⟨K,hK,hSK⟩ := upperUnipotent_isLimitOfCompactSubgroups E T b _ (hS.image hp)
  refine ⟨K.map (includeUnipotent E.Carrier a b), hK.image hi, ?_⟩
  intro u hu
  refine ⟨second E.Carrier a b u, hSK ⟨u,hu,rfl⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
  exact (show u.val.1 = 1 from u.property.1).symm

private theorem partial_locallyConstant (a b : ℕ) : letI := T.topology
    IsLocallyConstant (fun u => (character ψ.complex a b u : ℂ)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  cases b with
  | zero => exact IsLocallyConstant.of_constant _ (fun _ _ => rfl)
  | succ n =>
    have hp : Continuous (second E.Carrier a (n+1)) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hχ : IsLocallyConstant ψ.complex :=
      (T.isLocallyConstant_unitaryAdditiveCharacter ψ).comp (fun z : Circle => (z : ℂ))
    exact hχ.comp_continuous (continuous_toAdd.comp
      (UpperUnipotent.superdiagonalSumContinuous.continuous.comp hp))

theorem leviDerivative_exact : letI := T.topology
    PreservesFiniteLengthShortExact (leviDerivative.{v,w} T ψ ha hb) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup a
  let := T.generalLinearTopologicalGroup b
  intro A B D i q _ _ _ h
  let P := Mirabolic.continuousPullbackFunctor.{0,v,v,w} (R := ℂ)
    (e).symm.toMonoidHom (e).symm.continuous
  have hx := (Jacquet.Localization.characterLocalizationExactness
    (G := GeneralLinear a E.Carrier × GeneralLinear b E.Carrier)
    (V := (P.obj A)) (W := (P.obj B)) (X := (P.obj D))).2
    _ (partial_compact T a b) _ (partial_locallyConstant T ψ a b)
    _ (normalizes E.Carrier a b) (character_invariant ψ.complex a b)
    _ _ _ (hom (P.map i)) (hom (P.map q)) h.1 h.2.1 h.2.2 (P.obj B).isSmooth
  exact ⟨hx.1,hx.2.2,hx.2.1⟩

/-- Factorization of an irreducible on this Levi, retaining admissibility for the top derivative. -/
theorem leviPair_exists : letI := T.topology
    ∀ W : SmoothRep.{0,v,w} ℂ ((C).Levi E.Carrier), W.IsIrreducible →
    ∃ (X : SmoothRep.{0,v,w} ℂ (GeneralLinear a E.Carrier))
      (Y : SmoothRep.{0,v,w} ℂ (GeneralLinear b E.Carrier)),
      X.IsIrreducible ∧ Y.IsIrreducible ∧ X.IsAdmissible ∧ Y.IsAdmissible ∧
      Nonempty (W ≅ FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X Y)) := by
  let := T.topology
  intro W hW
  have had := CuspidalSupport.irreducibleLeviAdmissibility E T (a+b) C W hW
  obtain ⟨A,hA,hA',⟨f⟩⟩ := CuspidalSupport.padicLeviAdmissibleFactorization p E T (a+b)
    (Nat.add_pos_left ha b) C W hW had
  refine ⟨A 0,A 1,hA 0,hA 1,hA' 0,hA' 1,?_⟩
  have he : twoBlockFactors ha hb (A 0) (A 1) = A := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  exact ⟨SmoothRep.mkIso f⟩

local notation "P" => leviDerivative T ψ ha hb

theorem leviDerivative_tensor : letI := T.topology
    ∀ (X : SmoothRep.{0,v,w} ℂ (GeneralLinear a E.Carrier))
      (Y : SmoothRep.{0,v,w} ℂ (GeneralLinear b E.Carrier)),
      Nonempty ((P).obj (FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X Y)) ≅
        (firstFactorTopDerivative T ψ a b).obj (X,Y)) := by
  let := T.topology
  intro X Y
  obtain ⟨f⟩ := nonempty_twoBlockTensor_equiv T ha hb X Y
  obtain ⟨g⟩ := nonempty_partialDerivative_equiv T ψ a b _ _ ⟨f⟩
  obtain ⟨t⟩ := partialDerivativeTensor E T ψ a b
  exact ⟨SmoothRep.mkIso g ≪≫ t.app (X,Y)⟩

/-- Each tensor of irreducibles contributes the first factor once or zero times. -/
theorem leviDerivative_tensor_cases : letI := T.topology
    ∀ (X : SmoothRep.{0,v,w} ℂ (GeneralLinear a E.Carrier))
      (Y : SmoothRep.{0,v,w} ℂ (GeneralLinear b E.Carrier)),
      Y.IsIrreducible → Y.IsAdmissible →
      let V := (P).obj (FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X Y))
      Nonempty (V ≅ X) ∨ (Subsingleton V ∧ ¬ IsSupercuspidal Y.representation) := by
  let := T.topology
  intro X Y hY hAdm
  obtain ⟨i⟩ := leviDerivative_tensor T ψ ha hb X Y
  let U := (topDerivative T ψ b).obj Y
  rcases subsingleton_or_nontrivial U with h | h
  · right
    constructor
    · have hs : Subsingleton ((firstFactorTopDerivative T ψ a b).obj (X,Y)) :=
        inferInstanceAs (Subsingleton (X ⊗[ℂ] U))
      exact (hom_hom_injective i).subsingleton
    · intro hsc
      have he : Module.finrank ℂ U = 1 := finrank_topDerivative T ψ hb ⟨Y,hY,hsc⟩
      obtain ⟨f⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one he
      exact zero_ne_one (f.injective (Subsingleton.elim _ _))
  · left
    have ht := (RestrictionBridge.nontrivial_generalLinearRankCast_iff T (Nat.sub_self b)
      ((generalLinearDerivative T ψ b b le_rfl).obj Y)).mp h
    have hu : Module.finrank ℂ U = 1 := (finrank_rankCast T (Nat.sub_self b) _).trans
      (TwoSupercuspidalTopDerivatives.finrank_generalLinearDerivative_top_of_nontrivial
        T ψ hb Y hY hAdm ht)
    obtain ⟨f⟩ := nonempty_firstFactor_equiv X.representation U hu
    exact ⟨i ≪≫ SmoothRep.mkIso f⟩

theorem leviDerivative_finite : letI := T.topology
    PreservesFiniteLength (leviDerivative.{v,w} T ψ ha hb) := by
  let := T.topology
  apply preservesFiniteLength_of_irreducibles _ (leviDerivative_exact T ψ ha hb)
  intro W hW
  obtain ⟨X,Y,hX,hY,_,hAdm,⟨i⟩⟩ := leviPair_exists T ha hb W hW
  apply hasFiniteLength_of_iso ((P).mapIso i.symm)
  have ht := leviDerivative_tensor_cases T ψ ha hb X Y hY hAdm
  rcases ht with f | h
  · exact hasFiniteLength_of_iso (Classical.choice f).symm (SmoothRep.hasFiniteLength_of_isIrreducible hX)
  · let V := (P).obj (FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X Y))
    have : Subsingleton V.representation.asModule := h.1
    exact IsFiniteLength.of_subsingleton

end Langlands.Endoscopy.ECR.SymmetricBlocks
