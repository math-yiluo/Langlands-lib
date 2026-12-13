import Langlands.BaseChange.Unitary.SimilitudeRegularScalarExtension
import Langlands.BaseChange.Unitary.SimilitudeStabilizingWindow
import Langlands.Shimura.Unitary.NonsplitCompletionChart

/-! # A regular elliptic norm at the stabilizing place -/

open Langlands.Shimura.FiniteUnitary Langlands.Global.AdelicFunctoriality
open AlgebraicGeometry CategoryTheory NumberField Set
open _root_.Algebra
open Langlands.BaseChange Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj FiniteExtension

namespace Langlands.BaseChange.Unitary

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance high] leftQuotientMeasurableSpace

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "G₁" => PlaceGroupPoints k G (.inr D.v₁)
local notation "H₁" => PlaceGroupPoints k H (.inr D.v₁)

/-- Diagonal lift by the Weil unit on stabilizing-place points. -/
def stabilizingWeilLift : G₁ →* H₁ :=
  (G).affinePointsTarget j (CommAlgCat.of k (FiniteCompletion k D.v₁))

/-- The diagonal lift has ordered norm equal to the lift of the power. -/
theorem stabilizingWeilLift_norm (x : G₁) :
    IsSimilitudeStableNorm j τ l (x ^ l) (stabilizingWeilLift D x) := by
  let A := CommAlgCat.of k (FiniteCompletion k D.v₁)
  let θ := (H).affinePointsTarget (τ).asIso.hom A
  have hf : θ (stabilizingWeilLift D x) = stabilizingWeilLift D x := by
    apply (AffineWeil.unitGroundPointsEquiv k L G A).injective
    change AffineWeil.unitGroundPointsEquiv k L G A
      ((H).affinePointsTarget (AffineWeil.unitGaloisAction k L G D.generator) A
        ((G).affinePointsTarget j A x)) =
      AffineWeil.unitGroundPointsEquiv k L G A ((G).affinePointsTarget j A x)
    rw [AffineWeil.unitGaloisAction_groundPoints, AffineWeil.unitGroundPointsEquiv_unit,
      TensorGaloisPoint.conjugate_extend]
  change SimilitudeStablyConjugate (similitudeOrderedNorm θ l (stabilizingWeilLift D x))
    (stabilizingWeilLift D (x ^ l))
  simp only [similitudeOrderedNorm, Function.iterate_fixed hf, List.map_const', List.prod_replicate,
    List.length_range, map_pow]
  exact IsTwistedConjugate.refl _ _ _

/-- The completed quadratic center at the stabilizing place is a field. -/
theorem isField_stabilizingCenter : IsField (LocalCenter k M D.v₁) := by
  obtain ⟨w, hw, _⟩ := D.cmAtStabilizer
  let : Unique (FinitePlacesAbove M D.v₁) := ⟨⟨w⟩, hw⟩
  let e := AlgEquiv.ofBijective (finiteTensorMap (L := M) D.v₁)
    ((completedTensorComparison k M).1 D.v₁)
  let f := RingEquiv.piUnique fun r : FinitePlacesAbove M D.v₁ => FiniteCompletion M r.val
  exact (e.toRingEquiv.trans f).toMulEquiv.isField (Field.toIsField _)

/-- A power in the maximal-Witt model provides a regular elliptic norm. -/
theorem exists_stabilizing_regularNorm :
    ∃ x : G₁, IsSimilitudeRegularAt iG D.v₁ true (x ^ l) ∧
      IsSimilitudeStableNorm j τ l (x ^ l) (stabilizingWeilLift D x) := by
  let : CharZero (FiniteCompletion k D.v₁) := Algebra.charZero_of_charZero k _
  let : Field (LocalCenter k M D.v₁) := (isField_stabilizingCenter D).toField
  obtain ⟨q, -, hq⟩ := D.quasiSplitAtStabilizer
  obtain ⟨x, hx⟩ := exists_regularElliptic_power_baseChange D.basis s
    (localConjugation k M D.v₁) D.rank_pos D.cyclic.pos
    (exists_localConjugation_ne (K := M) D.v₁) q hq
  exact ⟨x, ⟨(Gm.baseChangeIso _).symm, hx⟩, stabilizingWeilLift_norm D x⟩

/-- Stabilizing bumps give a nonempty open set of regular elliptic norms. -/
theorem exists_stabilizingWindow (hBumps : SimilitudeStabilizingBumps D) :
    ∃ U : Set H₁, IsOpen U ∧ U.Nonempty ∧ U ⊆ similitudeStabilizingLocus D := by
  obtain ⟨_, hg, hu⟩ := exists_stabilizing_regularNorm D
  exact exists_stabilizingWindow_of_regularNorm D hBumps hg hu

end

end Langlands.BaseChange.Unitary
