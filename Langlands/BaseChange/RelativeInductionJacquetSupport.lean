import Langlands.BaseChange.RelativeRefinementCoordinates
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Classification.ProductLeviCuspidalJacquetAssembly
import Langlands.Representation.Parabolic.RefinedInductionJacquetSupport
import Langlands.Representation.Parabolic.RefinedInductionTensorProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Constituent support for relative induction after Jacquet -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric Parabolic CuspidalSupport ProductLeviCuspidalJacquetAssembly
open WeylBranchPieces (IsSubquotient)

universe v z₁ z₂ z₃

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{v} p}
  (T : F.TopologicalData) {n : ℕ} (B : BlockShape n)

/-- An irreducible constituent of relative induction after Jacquet on `π` already
occurs in any relative cuspidal induction containing `π`. -/
def RelativeInductionJacquetSupportStatement : Prop :=
  letI := T.topology
  letI := T.leviTopologicalGroup B
  ∀ (C D : BlockShape n), C.parabolic F.Carrier ≤ B.parabolic F.Carrier →
    ∀ (hD : D.parabolic F.Carrier ≤ B.parabolic F.Carrier)
      (X : Type z₁) [AddCommGroup X] [Module ℂ X]
      (ξ : Representation ℂ (C.Levi F.Carrier) X),
      ξ.IsIrreducible → IsLeviCuspidal C ξ →
      ∀ (V : Type z₂) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (B.Levi F.Carrier) V),
        IsSmooth π → π.IsIrreducible →
        ∀ (W : Type z₃) [AddCommGroup W] [Module ℂ W]
          (η : Representation ℂ (B.Levi F.Carrier) W),
          IsSmooth η → η.IsIrreducible →
          let I := Induction.smoothInduced (relParabolic F.Carrier B C)
            (ξ.comp (relProjection F.Carrier B C))
          IsSubquotient I π →
          IsSubquotient (Induction.smoothInduced (relParabolic F.Carrier B D)
            ((relJacquet hD π).comp (relProjection F.Carrier B D))) η →
          IsSubquotient I η

private theorem isSubquotient_of_rankZero {B : BlockShape 0}
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (I : Representation ℂ (B.Levi F.Carrier) Y)
    {V : Type z₂} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (B.Levi F.Carrier) V)
    {W : Type z₃} [AddCommGroup W] [Module ℂ W] (η : Representation ℂ (B.Levi F.Carrier) W)
    (hπ : π.IsIrreducible) (hη : η.IsIrreducible) (hIπ : IsSubquotient I π) :
    IsSubquotient I η := by
  let : IsEmpty (Fin B.length) :=
    ⟨fun i => Nat.not_lt_zero i.val (lt_of_lt_of_le i.isLt B.length_le)⟩
  let : Subsingleton (B.Levi F.Carrier) := inferInstance
  let := CharacterSeparation.nontrivial_of_isIrreducible hπ
  let := CharacterSeparation.nontrivial_of_isIrreducible hη
  obtain ⟨S, q, hq⟩ := hIπ
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨x, hx⟩ := hq v₀
  have hx₀ : x ≠ 0 := by
    intro h
    apply hv₀
    rw [← hx, h, map_zero]
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hx₀
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let r : S.toRepresentation.IntertwiningMap η :=
    { toLinearMap := ℓ.smulRight w
      isIntertwining' g := by
        rw [Subsingleton.elim g 1, map_one, map_one]
        rfl }
  have hr : r ≠ 0 := by
    intro h
    apply hw
    have hw' := congrArg (fun f : S.toRepresentation.IntertwiningMap η => f x) h
    simpa [r, hℓ] using hw'
  let := hη
  exact ⟨S, r, (Representation.IsIrreducible.surjective_or_eq_zero r).resolve_right hr⟩

set_option maxHeartbeats 1200000 in
theorem relativeInductionJacquet_constituentSupport :
    RelativeInductionJacquetSupportStatement.{v,z₁,z₂,z₃} T B := by
  let := T.topology
  let := T.leviTopologicalGroup B
  intro C D hC hD X _ _ ξ hξ hξc V _ _ π hπs hπ W _ _ η hηs hη I hIπ hJη
  by_cases hzero : n = 0
  · subst n
    exact isSubquotient_of_rankZero I π η hπ hη hIπ
  have hn : 0 < n := Nat.pos_of_ne_zero hzero
  obtain ⟨Q, rfl⟩ := Aubert.exists_refinement_of_cuts_subset B C (cuts_subset_of_parabolic_le hC)
  obtain ⟨S, rfl⟩ := Aubert.exists_refinement_of_cuts_subset B D (cuts_subset_of_parabolic_le hD)
  let χ := (relativeLeviHalfModulus T B Q)⁻¹
  let ξ' := universeLiftRepresentation.{max v z₂ z₃} (twist χ ξ)
  let eξ := universeLiftEquiv.{max v z₂ z₃} (twist χ ξ)
  have hξ' : ξ'.IsIrreducible :=
    (isIrreducible_iff_of_equiv eξ).mp ((isIrreducible_twist_iff χ ξ).mpr hξ)
  have hξ'c : IsLeviCuspidal (B.flatten Q) ξ' :=
    (isLeviCuspidal_iff_of_equiv (B.flatten Q) eξ).mp
      ((relativeCuspidalInductionNormalization T B Q X ξ).1.mpr hξc)
  obtain ⟨A, hA, ⟨eA⟩⟩ := exists_factors T B Q hn ξ' hξ' hξ'c
  obtain ⟨⟨eT, _⟩⟩ := refinedInductionTensor.{v,max v z₁ z₂ z₃} p F T n B Q A
  let P := SmoothRep.universeLift.{max v z₁ z₃} (SmoothRep.of π hπs)
  let Y := SmoothRep.universeLift.{max v z₁ z₂} (SmoothRep.of η hηs)
  let eπ := universeLiftEquiv.{max v z₁ z₃} π
  let eη := universeLiftEquiv.{max v z₁ z₂} η
  let L := FiniteTensor.externalSmoothObject
    (fun i => (T.normalizedParabolicInductionFunctor (Q i)).obj (A i))
  let J := (T.normalizedRefinedInductionFunctor B S).obj
    ((T.normalizedRefinedJacquetFunctor B S).obj P)
  let eL : I.Equiv L.representation := (relativeInductionEquiv T B Q ξ).trans
    ((normalizedRefinedInducedCongr T B Q
      (FiniteTensorFiltration.compCongr eξ (flattenedLeviEquiv F.Carrier B Q).symm.toMonoidHom)).trans
      ((normalizedRefinedInducedCongr T B Q (inducingEquiv T B Q eA)).trans eT))
  let eJ : (Induction.smoothInduced (relParabolic F.Carrier B (B.flatten S))
      ((relJacquet hD π).comp (relProjection F.Carrier B (B.flatten S)))).Equiv J.representation :=
    (relativeInductionJacquetEquiv T B S hD π).trans
      (normalizedRefinedInducedCongr T B S
        (RefinedJacquetTensor.normalizedRefinedJacquetCongr T B S eπ))
  have hPL : SmoothRep.IsSubquotient P L :=
    SmoothRep.isSubquotient_iff_representation.mpr
      (IsSubquotient.of_equiv_left eL.symm (hIπ.of_equiv_right eπ))
  have hYJ : SmoothRep.IsSubquotient Y J :=
    SmoothRep.isSubquotient_iff_representation.mpr
      (IsSubquotient.of_equiv_left eJ.symm (hJη.of_equiv_right eη))
  have hYL := refinedInductionJacquet_constituentSupport.{v,max z₁ z₂ z₃} T B Q S hn A
    (fun i => SmoothRep.hasFiniteLength_of_isIrreducible (hA i).1) (fun i => (hA i).2.2)
    P ((isIrreducible_iff_of_equiv eπ).mp hπ) hPL Y
    ((isIrreducible_iff_of_equiv eη).mp hη) hYJ
  exact IsSubquotient.of_equiv_left eL
    ((SmoothRep.isSubquotient_iff_representation.mp hYL).of_equiv_right eη.symm)

end Langlands.BaseChange.TwistedLeviPaleyWiener
