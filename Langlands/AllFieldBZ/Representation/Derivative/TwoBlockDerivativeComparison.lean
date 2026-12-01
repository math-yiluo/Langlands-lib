import Langlands.AllFieldBZ.Representation.Derivative.PartialDerivativeExteriorTensorProof
import Langlands.AllFieldBZ.Representation.Derivative.PartialDerivativeJacquetComparisonProof
import Langlands.Representation.Classification.SegmentHeadJacquetStatement
import Langlands.Representation.Derivative.LevelCalculus
import Langlands.Representation.Derivative.OrderedCuspidalProductNondegeneracyProof
import Langlands.Representation.Shahidi.IntertwiningInduced

/-! Derivatives from normalized Jacquet restriction at two positive blocks. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open CategoryTheory
open scoped TensorProduct

namespace Langlands.AllFieldBZ.Derivative

open Langlands.GeneralLinear
open Langlands.Derivative.PartialTensor (exteriorFunctor firstFactorFunctor)
open Langlands.Derivative.LevelCalculus (subsingleton_iff_of_iso)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
variable (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)

private theorem cast_subsingleton {a b : ℕ} (h : a = b) :
    letI := T.topology
    ∀ X : SmoothRep.{0,uF,uV} ℂ (GeneralLinear a F.Carrier),
      Subsingleton ((generalLinearRankCast T h).obj X) ↔ Subsingleton X := by
  subst b
  intro X
  rfl

/-- Vanishing of the two-block Jacquet module forces vanishing of the
derivative of order equal to the second block size. -/
theorem subsingleton_derivative_of_jacquet {N a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = N) (hbN : b ≤ N) :
    letI := T.topology
    ∀ X : SmoothRep.{0,uF,uV} ℂ (GeneralLinear N F.Carrier),
      Subsingleton ((T.normalizedJacquetFunctor (BlockShape.ofPair a b ha hb h)).obj X) →
        Subsingleton ((generalLinearDerivative T ψ N b hbN).obj X) := by
  subst N
  let := T.topology
  intro X hJ
  obtain ⟨e⟩ := partialDerivativeJacquetComparison.{uF,uV} F T ψ a b ha hb
  have hQ : Subsingleton ((partialDerivative T ψ a b).obj
      ((positiveTwoBlockNormalizedJacquet T a b ha hb).obj X)) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨s, rfl⟩ := partialDerivativeMk_surjective T ψ a b _ x
    obtain ⟨t, rfl⟩ := partialDerivativeMk_surjective T ψ a b _ y
    have hst : s = t := @Subsingleton.elim _ hJ s t
    rw [hst]
  exact (cast_subsingleton T (Nat.add_sub_cancel a b) _).mp
    ((subsingleton_iff_of_iso (e.app X)).mpr hQ)

private theorem pairTensorIso (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    letI := T.topology
    let C := _root_.Langlands.Shahidi.twoBlocks a b ha hb
    ∀ (A : ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (C.size i) F.Carrier)),
      Nonempty (((Langlands.Derivative.Mirabolic.continuousPullbackFunctor (R := ℂ)
          (_root_.Langlands.Shahidi.twoBlockLeviContinuousEquiv ha hb F.Carrier).symm.toMonoidHom
          (_root_.Langlands.Shahidi.twoBlockLeviContinuousEquiv ha hb F.Carrier).symm.continuous).obj
        (FiniteTensor.externalSmoothObject A)) ≅ exteriorFunctor.obj (A 0, A 1)) := by
  let := T.topology
  intro C A
  refine ⟨SmoothRep.mkIso (Representation.Equiv.mk
    (_root_.Langlands.Shahidi.pairSplit (fun i => (A i : Type uV))) ?_)⟩
  intro g
  apply LinearMap.ext
  intro x
  exact _root_.Langlands.Shahidi.pairSplit_external (fun i => (A i).representation)
    ((_root_.Langlands.Shahidi.twoBlockLeviContinuousEquiv ha hb F.Carrier).symm g) x

/-- A two-block Jacquet tensor determines the derivative by taking the
top derivative of its second factor. -/
theorem derivative_iso_of_twoBlockJacquet {N a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = N) (hbN : b ≤ N) (hcast : N - b = a) :
    letI := T.topology
    let C := BlockShape.ofPair a b ha hb h
    ∀ (X : SmoothRep.{0,uF,uV} ℂ (GeneralLinear N F.Carrier))
      (A : ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (C.size i) F.Carrier)),
      Nonempty ((T.normalizedJacquetFunctor C).obj X ≅ FiniteTensor.externalSmoothObject A) →
      Nonempty ((generalLinearRankCast T hcast).obj
          ((generalLinearDerivative T ψ N b hbN).obj X) ≅
        firstFactorFunctor.obj (A (0 : Fin 2), (topDerivative T ψ b).obj (A (1 : Fin 2)))) := by
  subst N
  let := T.topology
  intro C X A ⟨eJ⟩
  let P := Langlands.Derivative.Mirabolic.continuousPullbackFunctor (R := ℂ)
    (_root_.Langlands.Shahidi.twoBlockLeviContinuousEquiv ha hb F.Carrier).symm.toMonoidHom
    (_root_.Langlands.Shahidi.twoBlockLeviContinuousEquiv ha hb F.Carrier).symm.continuous
  obtain ⟨eP⟩ := pairTensorIso.{uF,uV} T a b ha hb A
  obtain ⟨eD⟩ := partialDerivativeJacquetComparison.{uF,uV} F T ψ a b ha hb
  obtain ⟨eT⟩ := partialDerivativeExteriorTensor.{uF,uV} F T ψ a b
  exact ⟨eD.app X ≪≫ (partialDerivative T ψ a b).mapIso (P.mapIso eJ ≪≫ eP) ≪≫
    eT.app (A (0 : Fin 2), A (1 : Fin 2))⟩

/-- When the top derivative of the last Jacquet factor vanishes, so does
the derivative of the original representation at the size of that factor. -/
theorem subsingleton_derivative_of_twoBlockJacquet {N a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = N) (hbN : b ≤ N) :
    letI := T.topology
    let C := BlockShape.ofPair a b ha hb h
    ∀ (X : SmoothRep.{0,uF,uV} ℂ (GeneralLinear N F.Carrier))
      (A : ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (C.size i) F.Carrier)),
      Nonempty ((T.normalizedJacquetFunctor C).obj X ≅ FiniteTensor.externalSmoothObject A) →
      Subsingleton ((topDerivative T ψ b).obj (A (1 : Fin 2))) →
        Subsingleton ((generalLinearDerivative T ψ N b hbN).obj X) := by
  let := T.topology
  intro C X A hJ hB
  have hcast : N - b = a := by omega
  obtain ⟨e⟩ := derivative_iso_of_twoBlockJacquet T ψ ha hb h hbN hcast X A hJ
  let := hB
  have hs : Subsingleton (firstFactorFunctor.obj
      (A (0 : Fin 2), (topDerivative T ψ b).obj (A (1 : Fin 2)))) := by
    change Subsingleton (A (0 : Fin 2) ⊗[ℂ] (topDerivative T ψ b).obj (A (1 : Fin 2)))
    infer_instance
  exact (cast_subsingleton T hcast _).mp ((subsingleton_iff_of_iso e).mpr hs)

/-- A top derivative that is a line leaves just the first Jacquet factor. -/
theorem derivative_iso_first_of_twoBlockJacquet {N a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = N) (hbN : b ≤ N) (hcast : N - b = a) :
    letI := T.topology
    let C := BlockShape.ofPair a b ha hb h
    ∀ (X : SmoothRep.{0,uF,uV} ℂ (GeneralLinear N F.Carrier))
      (A : ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (C.size i) F.Carrier)),
      Nonempty ((T.normalizedJacquetFunctor C).obj X ≅ FiniteTensor.externalSmoothObject A) →
      Module.finrank ℂ ((topDerivative T ψ b).obj (A (1 : Fin 2))) = 1 →
      Nonempty ((generalLinearRankCast T hcast).obj
        ((generalLinearDerivative T ψ N b hbN).obj X) ≅ A (0 : Fin 2)) := by
  let := T.topology
  intro C X A hJ hB
  obtain ⟨e⟩ := derivative_iso_of_twoBlockJacquet T ψ ha hb h hbN hcast X A hJ
  obtain ⟨eB⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hB
  exact ⟨e ≪≫ SmoothRep.mkIso
    (Langlands.Derivative.OrderedCuspidalProductNondegeneracy.firstFactorLineEquiv
      (A (0 : Fin 2)).representation _ eB.symm)⟩

end Langlands.AllFieldBZ.Derivative
