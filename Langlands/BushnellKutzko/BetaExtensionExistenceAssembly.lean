import Langlands.BushnellKutzko.BetaExtensionReduction
import Langlands.BushnellKutzko.BetaExtensionRelativeOrders
import Langlands.BushnellKutzko.BetaExtensionAlgebra
import Langlands.BushnellKutzko.HeisenbergIntertwiningDimensionProof
import Langlands.BushnellKutzko.HeisenbergRepresentationReduction
import Langlands.BushnellKutzko.MaximalOrderBetaExtensionStatement
import Langlands.BushnellKutzko.NestedBetaExtensionInductionProof
import Langlands.BushnellKutzko.NestedBetaExtensionTransferProof
import Langlands.BushnellKutzko.PureStratumSimpleApproximationProof
import Langlands.BushnellKutzko.SimpleCharacterIntertwiningProof
import Langlands.BushnellKutzko.SimpleCharacterPairingProof
import Langlands.BushnellKutzko.SimpleCharacterTransferSequences
import Langlands.BushnellKutzko.SimpleCharacterTransferStatement
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof

/-! # Existence of `β`-extensions from the maximal order (BK93 (5.2.2)(i)) -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

universe uF uV uW uW₁ uW₂

set_option maxHeartbeats 4000000 in
/-- **BK93 (5.2.2)(i), reduction to the maximal order.** Existence of `β`-extensions for
maximal orders, the Heisenberg representations (BK93 (5.1.1)), the transfer of simple characters
(BK93 (3.6.1)), the transport of `β`-extensions along nested orders (BK93 (5.2.5)) and the
intertwining of the transported representation (BK93 (5.2.7), reduction step) give the existence
of `β`-extensions for every nonscalar simple stratum of depth zero.

Given `[𝔄, n, 0, β]`, the stratum `[𝔄_M, n_M, 0, β]` is put on a coarsening of the chain of `𝔄`
of relative period one, so that `𝔅_M` is maximal and every lattice of `𝔄_M` is a lattice of
`𝔄`. The simple character is transferred to `𝔄_M`, a Heisenberg representation and a
`β`-extension are chosen there, and the `β`-extension is transported back. -/
theorem betaExtensionNonscalarExistence_of_maximal
    (hMax : MaximalOrderBetaExtensionStatement.{uF, uV, 0})
    (hHeis : HeisenbergRepresentationStatement.{uF, uV, 0, 0, 0})
    (hTransfer : SimpleCharacterTransferStatement.{uF, uV})
    (hInd : NestedBetaExtensionInductionStatement.{uF, uV, 0, uW, 0})
    (hTr : NestedBetaExtensionTransferStatement.{uF, uV, 0, uW, 0, uW}) :
    BetaExtensionNonscalarExistenceStatement.{uF, uV, uW} := by
  classical
  intro F _ _ _ _ V _ _ ψF hψ S hr hS _ q θ hθ W _ _ η hη
  obtain ⟨T, hTr0, hTb, hTs, href, hTper⟩ := exists_simple_stratum_period_one_refining S hr hS
  obtain ⟨qT, -, -⟩ := Stratum.exists_exact_definingSequenceChoice pureStratumSimpleApproximation
    T hTs
  obtain ⟨θT, ⟨hθT, hagree⟩, -⟩ := hTransfer F V ψF hψ S T 0 0 hTb.symm hr hTr0 hS hTs q qT
    (by simp only [Nat.zero_div]) θ hθ
  have hagree' : characterAgreesOn (simpleHGroup T.chain T.n T.b qT.tail 1 ⊓
      simpleHGroup S.chain S.n S.b q.tail 1) θT θ (fun _ => 1) := by
    intro g
    obtain ⟨h₁, h₂, e⟩ := hagree ⟨g, g.2.2, g.2.1⟩
    refine ⟨h₂, h₁, ?_⟩
    rw [mul_one] at e ⊢
    exact e.symm
  obtain ⟨⟨d, ηT, hηT⟩, -, -⟩ := hHeis F V ψF hψ T hTr0 hTs qT θT hθT
  obtain ⟨d', κT, hκT⟩ := hMax F V ψF hψ T hTr0 hTs hTper qT θT hθT (Fin d → ℂ) ηT hηT
  have hb : S.b = T.b := hTb.symm
  obtain ⟨κ, hκres, hκE⟩ := hInd F V ψF hψ T S hb hTr0 hr hTs hS href qT q θT hθT θ hθ hagree'
    (Fin d → ℂ) ηT hηT W η hη (Fin d' → ℂ) κT hκT
  have hκ : IsBetaExtension S.chain S.n S.b q.tail η κ := by
    refine hTr F V ψF hψ T S hb hTr0 hr hTs hS href qT q θ hθ W η hη (Fin d → ℂ) ηT
      (Fin d' → ℂ) κT hκT W κ ?_ hκE
    rw [hκres]
    exact ⟨Representation.Equiv.refl _⟩
  exact betaExtension_on_coordinates hκ

/-- **BK93 (5.2.2)(i)–(ii) from the maximal order.** Existence for maximal orders and the
transfer of simple characters give the existence of `β`-extensions on every chain. The
Heisenberg intertwining dimension formula gives the multiplicity used in the classification. -/
theorem betaExtension_of_maximal_and_transfer
    (hMax : MaximalOrderBetaExtensionStatement.{uF, uV, 0})
    (hTransfer : SimpleCharacterTransferStatement.{uF, uV}) :
    BetaExtensionStatement.{uF, uV, uW, uW₁, uW₂} :=
  betaExtension_of_dimension_and_nonscalar heisenbergIntertwiningDimension
    (betaExtensionNonscalarExistence_of_maximal hMax
      (heisenbergRepresentation_of simpleCharacterPairing simpleCharacterIntertwining
        simpleStratumGroupProperties)
      hTransfer nestedBetaExtensionInduction nestedBetaExtensionTransfer)

end Langlands.BushnellKutzko
