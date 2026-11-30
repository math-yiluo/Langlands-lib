import Langlands.BaseChange.RelativeGeometricTwistedTrace
import Langlands.BaseChange.RelativeGeometricPieceTrace
import Langlands.BaseChange.TwistedLeviInductionTransferProof
import Langlands.Representation.Aubert.CutTransitionMaps
import Langlands.Representation.Aubert.RefinementCuts
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Exponents.ArbitraryParabolicLeviPoints
import Langlands.Representation.Parabolic.RefinedFiniteLengthFunctorProof
import Langlands.Representation.Parabolic.UpperRefinedJacquetAdmissibilityProof
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTwist

/-! # The relative geometric expansion in unnormalized induction coordinates -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric HarmonicAnalysis Induction MeasureTheory
open scoped MonoidAlgebra

universe u v z

section Coefficient

open Aubert.General.RepresentedParabolic (subgroupCongrContinuous)

variable {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} (T : D.TopologicalData)
  {n : ℕ} (H K : BlockShape n) (L : BlockRefinement H) (R : BlockRefinement K)
  (w : Equiv.Perm (Fin n))
  (hL : sourceLevi D.Carrier H K w = refinedLevi D.Carrier H L)
  (hR : sourceLevi D.Carrier K H w⁻¹ = refinedLevi D.Carrier K R)
  {V : Type z} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (H.Levi D.Carrier) V)

local notation "E" => D.Carrier
local notation "C" => K.flatten R
local notation "J" => T.normalizedRefinedJacquet H L ρ
local notation "ω" => refinedIntersectionTransport E H K w L R hL hR J
set_option quotPrecheck false in
local notation "ωf" => (ω).comp (flattenedLeviEquiv E K R).toMonoidHom

/-- Inverse intersection conjugation and flattening preserve admissibility
and finite length of the normalized source Jacquet quotient. -/
private theorem geometricCoefficient_admissible_finiteLength :
    letI := T.topology
    IsAdmissible ρ → IsFiniteLength ℂ[H.Levi E] ρ.asModule →
      IsAdmissible (ωf) ∧ IsFiniteLength ℂ[(C).Levi E] (Representation.asModule (ωf)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro hρ hfin
  let e := (flattenedLeviEquivContinuous E K R).trans
    ((subgroupCongrContinuous hR.symm).trans
      ((intersectionLeviConjugationContinuous E H K w).symm.trans
        (subgroupCongrContinuous hL)))
  have hJ := Parabolic.isAdmissible_normalizedRefinedJacquet D T H L V ρ hρ
  let X := SmoothRep.of ρ hρ.1
  have hJfin : IsFiniteLength ℂ[refinedLevi E H L] (J).asModule :=
    (Parabolic.normalizedRefinedFiniteLengthExactness.{v, z} D T).2.1 n H L X hfin
  change IsAdmissible ((J).comp e.toMonoidHom) ∧
    IsFiniteLength ℂ[(C).Levi E] (Representation.asModule ((J).comp e.toMonoidHom))
  exact ⟨isAdmissible_comp_continuousMulEquiv _ e hJ,
    (FiniteLengthAssembly.finiteLength_comp_surjective_iff _ _ e.surjective).mp hJfin⟩

end Coefficient

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B : BlockShape n) (Q S : BlockRefinement B)

local notation "E" => D.Carrier
local notation "H" => B.flatten Q
local notation "K" => B.flatten S
local notation "χQ" => relativeLeviHalfModulus T B Q
local notation "χS" => relativeLeviHalfModulus T B S
local notation "Pq" => relParabolic E B H
local notation "pq" => relProjection E B H

/-- The relative Jacquet trace of the unnormalized relative induction is a
sum of unnormalized induced traces on the intersection refinements. The
source half modulus is inverted before taking the normalized Jacquet quotient.
The output half modulus restricts to each target refinement via its Levi section. -/
theorem exists_relativeGeometricInductionTrace (hn : 0 < n)
    (hS : (K).parabolic E ≤ B.parabolic E) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    letI := T.leviT2Space K
    letI := T.leviLocallyCompactSpace K
    ∃ (b : ℕ) (w : Fin b ≃ BlockMinimalRepresentatives B Q S)
      (L : Fin b → BlockRefinement H) (R : Fin b → BlockRefinement K)
      (hL : ∀ i, IsIntersectionRefinement (F := E) H K (w i).val.val (L i))
      (hR : ∀ i, IsIntersectionRefinement (F := E) K H (w i).val.val⁻¹ (R i)),
      ∀ [TotallyDisconnectedSpace ((K).Levi E)] [MeasurableSpace ((K).Levi E)]
        [BorelSpace ((K).Levi E)]
        (μ : Measure ((K).Levi E)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant],
      ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (k : ℕ), k ≠ 0 → σ ^ k = 1 →
      ∀ (V : Type z) [AddCommGroup V] [Module ℂ V]
        (Ξ : Representation ℂ ((H).Levi E) V) (_hΞ : IsAdmissible Ξ)
        (_hfin : IsFiniteLength ℂ[(H).Levi E] Ξ.asModule)
        (a : Ξ.Equiv (Ξ.comp (leviAut σ H).toMonoidHom)),
        let τ := smoothInduced Pq (Ξ.comp pq)
        let A := relInducedSigmaIntertwiner σ B H Ξ a
        let J := relJacquet hS τ
        let ρ := twist (χQ)⁻¹ Ξ
        let c := twistTwistedIntertwiner (leviAut σ H) (χQ)⁻¹
          (fun m => congrArg Inv.inv (relativeLeviHalfModulus_entrywise T B Q σ m)) a
        let C := fun i => (K).flatten (R i)
        let hC : ∀ i, (C i).parabolic E ≤ (K).parabolic E :=
          fun i => Aubert.parabolic_le_of_cuts_subset (Aubert.cuts_subset_flatten K (R i))
        let ω := fun i => refinedIntersectionTransport E H K (w i).val.val
          (L i) (R i) (hL i).2.1 (hR i).2.1 (T.normalizedRefinedJacquet H (L i) ρ)
        let η := fun i => relativeCharacterRestriction (hC i) χS
        let ξ := fun i => twist (η i) (twist (relativeLeviHalfModulus T K (R i))
          ((ω i).comp (flattenedLeviEquiv E K (R i)).toMonoidHom))
        ∀ (hJ : IsAdmissible J),
          ∃ (hησ : ∀ i m, η i (leviAut σ (C i) m) = η i m)
            (hI : ∀ i, IsAdmissible (smoothInduced (relParabolic E K (C i))
              ((ξ i).comp (relProjection E K (C i))))),
            (∀ i, IsAdmissible (ξ i) ∧ IsFiniteLength ℂ[(C i).Levi E] (ξ i).asModule) ∧
            twistedDistribution μ J hJ (relJacquetSigmaIntertwiner σ hS A).toLinearMap =
              ∑ i, twistedDistribution μ _ (hI i)
                (relInducedSigmaIntertwiner σ K (C i) (ξ i)
                  (twistTwistedIntertwiner (leviAut σ (C i)) (η i) (hησ i)
                    (twistTwistedIntertwiner (leviAut σ (C i))
                      (relativeLeviHalfModulus T K (R i))
                      (relativeLeviHalfModulus_entrywise T K (R i) σ)
                      (geometricCoefficientSigmaEquiv T H (L i) ρ K (R i)
                        (w i).val.val (hL i).2.1 (hR i).2.1 σ c)))).toLinearMap := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  let := T.leviT2Space K
  let := T.leviLocallyCompactSpace K
  obtain ⟨b, w, L, R, hL, hR, hgeom⟩ :=
    exists_relativeGeometricTwistedTrace.{u, v, z} (F := F) T B Q S hn hS
  refine ⟨b, w, L, R, hL, hR, ?_⟩
  intro _ _ _ μ _ _ _ σ k hk hσ V _ _ Ξ hΞ hfin a τ A J ρ c C hC ω η ξ hJ
  obtain ⟨hP, dP, hsum, hdP⟩ := hgeom μ σ k hk hσ V Ξ hΞ.1 a hJ
  let aω := fun i => geometricCoefficientSigmaEquiv T H (L i) ρ K (R i)
    (w i).val.val (hL i).2.1 (hR i).2.1 σ c
  choose hI₀ hcomp using fun i : Fin b =>
    geometricPieceTwistedTrace_eq_relative T K (R i) (ω i)
      μ σ (aω i) (hP i) (dP i) (fun f m =>
        (hdP i f m).trans
          (geometricCoefficientSigmaEquiv_apply T H (L i) ρ K (R i)
            (w i).val.val (hL i).2.1 (hR i).2.1 σ c _).symm)
  have hχ := isOpen_ker_relativeLeviHalfModulus T B S
  have hker (i : Fin b) : (relProjection E K (C i)).ker ≤
        ((χS).comp (relParabolic E K (C i)).subtype).ker := by
    intro q hq
    exact refinedUnipotent_le_ker_relativeLeviHalfModulus T B S (R i)
      ((mem_relProjection_ker_iff E K (R i) q).mp hq)
  choose hησ hI hmove using fun i : Fin b =>
    characterTwistDistribution_relInduced μ σ (hC i) χS hχ
      (relativeLeviHalfModulus_entrywise T B S σ) (hker i) _
      (twistTwistedIntertwiner (leviAut σ (C i)) (relativeLeviHalfModulus T K (R i))
        (relativeLeviHalfModulus_entrywise T K (R i) σ) (aω i)) (hI₀ i)
  refine ⟨hησ, hI, ?_, hsum.trans (Finset.sum_congr rfl fun i _ =>
    (congrArg (characterTwistDistribution χS hχ) (hcomp i)).trans (hmove i))⟩
  intro i
  have hρ : IsAdmissible ρ :=
    (isAdmissible_twist_iff _ _ (isOpen_ker_inv (isOpen_ker_relativeLeviHalfModulus T B Q))).mpr hΞ
  have hρfin : IsFiniteLength ℂ[(H).Levi E] ρ.asModule :=
    (finiteLength_twist_iff _ _).mpr hfin
  obtain ⟨hω, hωfin⟩ := geometricCoefficient_admissible_finiteLength T H K (L i) (R i)
    (w i).val.val (hL i).2.1 (hR i).2.1 ρ hρ hρfin
  have hη : IsOpen ((η i).ker : Set ((C i).Levi E)) :=
    hχ.preimage (continuous_subtype_val.comp (continuous_relLeviSection (hC i)))
  exact ⟨(isAdmissible_twist_iff _ _ hη).mpr
      ((isAdmissible_twist_iff _ _ (isOpen_ker_relativeLeviHalfModulus T K (R i))).mpr hω),
    (finiteLength_twist_iff _ _).mpr ((finiteLength_twist_iff _ _).mpr hωfin)⟩

end Langlands.BaseChange.TwistedLeviPaleyWiener
