import Langlands.BushnellKutzko.MaximalOrderBetaExtensionStatement
import Langlands.BushnellKutzko.SplitTypeJacquet.FineParabolicReorder
import Langlands.BushnellKutzko.SplitTypeJacquet.NestedParabolicHom
import Langlands.BushnellKutzko.SplitTypeJacquet.ReorderedLayerData
import Langlands.BushnellKutzko.SplitTypeJacquet.ReorderedStrata
import Langlands.BushnellKutzko.SplitTypeJacquet.SeparatedJacquet
import Langlands.BushnellKutzko.BetaExtensionTwistProof
import Langlands.Representation.CuspidalSupport.GroupTransport

/-! # Jacquet nonvanishing for split types of level `(x, 0)`, `x > 0` -/

noncomputable section

open Representation ValuativeRel Langlands.GeneralLinear

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uπ uρ

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

local notation "V" => (Fin n → F)

private local instance endTopology : TopologicalSpace (Module.End F V) :=
  moduleTopology F (Module.End F V)
private local instance endTopologicalRing : IsTopologicalRing (Module.End F V) :=
  IsModuleTopology.isTopologicalRing F (Module.End F V)

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The positive first level case follows from simple character transfer, the
Heisenberg and beta-extension theorems, and the two nested extension assertions. -/
theorem positiveZeroSplitType_jacquet
    (hTransfer : SimpleCharacterTransferStatement.{uF, uF})
    (hHeis : HeisenbergRepresentationStatement.{uF, uF, 0, 0, 0})
    (hMax : MaximalOrderBetaExtensionStatement.{uF, uF, 0})
    (hCompare : BetaExtensionDeterminantComparisonStatement.{uF, 0, 0, uF})
    (hNestedInd : NestedBetaExtensionInductionStatement.{uF, uF, 0, 0, 0})
    (hNestedTransfer : NestedBetaExtensionTransferStatement.{uF, uF, 0, 0, 0, 0})
    (hn : 0 < n) (ψ : AddChar F ℂ)
    (π : SmoothRep.{0, uF, uπ} ℂ (GeneralLinear n F)) (hπ : IsAdmissible π.representation)
    {K : Subgroup (GeneralLinear n F)} (ρ : SmoothRep.{0, uF, uρ} ℂ K) {x : ℚ}
    (hρ : IsPositiveZeroSplitType ψ x (glRepresentationToAut ρ)) (hc : ContainsType π ρ) :
    HasProperJacquetModule π.representation := by
  obtain ⟨hψ, -, S, qS, hsS, hrS, -, θS, hθS, dηS, ηS, hηS, dκS, κS, hκS,
    dξS, ξS, aS, -, hξS, hne, ⟨eξS⟩, hpair⟩ := hρ
  obtain ⟨fS, hfS⟩ := exists_aut_intertwiner_of_containsType π ρ hc (κS.tprod ξS) hpair
  let πAut := π.representation.comp (generalLinearToLinContinuous (F := F) (n := n)).symm.toMonoidHom
  have hπAut : IsAdmissible πAut := isAdmissible_comp_continuousMulEquiv π.representation
    (generalLinearToLinContinuous (F := F) (n := n)).symm hπ
  let E := elementAlgebra S.b
  let : Field E := hsS.1.1.fst.toField
  let : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  let : IsDiscreteValuationRing (subfieldIntegers F E) := subfieldIntegers_isDiscreteValuationRing F E
  let := subfieldIntegers_isFractionRing F E
  let : TopologicalSpace E :=
    (LocalField.FiniteExtension.normedField F E).toNormedField.toUniformSpace.toTopologicalSpace
  let : ValuativeRel E := LocalField.FiniteExtension.valuativeRel F E
  let : IsNonarchimedeanLocalField E := LocalField.FiniteExtension.isLocalField F E
  let φ := subfieldIntegerEquiv F E
  have hφ : ∀ y, algebraMap 𝒪[E] E (φ y) = algebraMap _ E y := fun _ => rfl
  let hS := hsS.1.1.snd
  let : FiniteDimensional E V := (S.chain.subfieldChain E hS).finiteDimensional
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdim : 0 < Module.finrank E V := Module.finrank_pos
  obtain ⟨m, hV⟩ : ∃ m, Module.finrank E V = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hdim).symm⟩
  let ϖ := unif_irreducible (F := E)
  have hb := subfieldEmbedding_elementGenerator S.b hsS.1.1.fst
  have hβ := adjoin_elementGenerator S.b
  let CS := centralizerChain φ hφ S.chain hS
  let bS := transportLayerData φ hφ S.chain hS aS
  obtain ⟨σ, j, hj₀, hj, hsep⟩ := exists_reorderedLayerData_separated φ hφ S.chain hS aS ϖ hV hne
  let LM := commonCoarsening φ hφ S.chain hS
  let LR := reorderedTypeChain φ hφ S.chain hS aS ϖ σ
  let hM := commonCoarsening_normalized φ hφ S.chain hS
  let hR := reorderedTypeChain_normalized φ hφ S.chain hS aS ϖ σ
  let aR := reorderedLayerData φ hφ S.chain hS aS ϖ σ
  obtain ⟨nM, hnM, hvM, hsM, qM, _, _⟩ := exists_depthZeroStratumChoice S hsS hrS hb hβ LM hM
  obtain ⟨nR, hnR, hvR, hsR, qR, _, _⟩ := exists_depthZeroStratumChoice S hsS hrS hb hβ LR hR
  let M : Stratum 𝒪[F] F V := ⟨LM, nM, 0, S.b, hnM, hvM⟩
  let R : Stratum 𝒪[F] F V := ⟨LR, nR, 0, S.b, hnR, hvR⟩
  have hrM : M.r = 0 := rfl
  have hrR : R.r = 0 := rfl
  have hbM : S.b = M.b := rfl
  have hbR : R.b = M.b := rfl
  have hper : (centralizerChain φ hφ M.chain hM).period = 1 :=
    commonCoarsening_centralizerPeriod φ hφ S.chain hS
  have hram : M.chain.period = elementRamificationIndex F M.b := by
    rw [period_eq_ramification_mul_centralizerPeriod φ hφ M.chain hM, hper, mul_one]
    change subfieldRamificationIndex F E = elementRamificationIndex F S.b
    simp only [elementRamificationIndex, dite_eq_left hsS.1.1.fst]
    rfl
  have hnestS (i : ℤ) : ∃ k : ℤ, S.chain.lattice k = M.chain.lattice i :=
    ⟨i * CS.period, (commonCoarsening_lattice φ hφ S.chain hS i).symm⟩
  have hnestR (i : ℤ) : ∃ k : ℤ, R.chain.lattice k = M.chain.lattice i :=
    ⟨i * CS.period, (commonCoarsening_lattice_reordered φ hφ S.chain hS bS.basis ϖ σ i).symm⟩
  obtain ⟨hSM, hMS⟩ := commonCoarsening_unitBounds φ hφ S.chain hS
  obtain ⟨hRM, hMR⟩ := commonCoarsening_reordered_unitBounds φ hφ S.chain hS bS.basis ϖ σ
  have h₀S : (centralizerChain φ hφ M.chain hM).lattice 0 = CS.lattice 0 := by
    apply SetLike.coe_injective
    change (M.chain.lattice 0 : Set V) = (S.chain.lattice 0 : Set V)
    rw [show M.chain = LM from rfl,
      commonCoarsening_lattice φ hφ S.chain hS 0, zero_mul]
  have h₀R : (centralizerChain φ hφ M.chain hM).lattice 0 =
      (centralizerChain φ hφ R.chain hR).lattice 0 := by
    apply SetLike.coe_injective
    change (M.chain.lattice 0 : Set V) = (R.chain.lattice 0 : Set V)
    rw [show M.chain = LM from rfl,
      commonCoarsening_lattice_reordered φ hφ S.chain hS bS.basis ϖ σ 0, zero_mul]
    rfl
  obtain ⟨θM, hθM, -, hagreeMS, dηM, ηM, hηM⟩ :=
    exists_heisenberg_of_depthZeroTransfer hTransfer hHeis ψ hψ S M hbM hrS hrM hsS hsM qS qM θS hθS
  obtain ⟨dκM, κM, hκM⟩ := hMax F V ψ hψ M hrM hsM hram qM θM hθM _ ηM hηM
  have hδM := maximalJReduction_isResidueDeterminant M hrM hsM qM CS hper h₀S bS.rank bS.basis
    _ ϖ m (layerEquivV hV bS)
  obtain ⟨χ, hκM', fM, hfM⟩ := exists_parabolicIntertwiner_of_fine φ hφ M S hM hb hβ hS hSM hMS
    hper h₀S aS hV hrM hsM qM hrS hsS qS hbM πAut hNestedInd hNestedTransfer ψ hψ hnestS
    θM hθM θS hθS hagreeMS ηM hηM ηS hηS κM hκM hCompare hδM κS hκS ξS hξS eξS fS hfS
  let red := maximalJReduction φ hφ M hM hb hβ CS hper h₀S bS.basis ϖ (layerEquivV hV bS) hrM hsM qM
  let κM' := Langlands.twist (χ.comp (determinant.comp red)) κM
  have hlabels := (reorderedLayerData_labels φ hφ S.chain hS aS ϖ σ hV).symm
  obtain ⟨fP, hfP⟩ := exists_fineParabolicIntertwiner_of_labels_eq φ hφ M hM hb hβ hper hrM hsM qM hV
    S.chain R.chain hS hR hSM hRM h₀S h₀R aS aR hlabels κM' hκM'.2.1 πAut hπAut fM hfM
  obtain ⟨θR, hθR, hagreeMR, -, dηR, ηR, hηR⟩ :=
    exists_heisenberg_of_depthZeroTransfer hTransfer hHeis ψ hψ M R hbR.symm hrM hrR hsM hsR qM qR θM hθM
  obtain ⟨κR, hκR, dξR, ξR, hξRsm, hξRtriv, ⟨eξR⟩, fR, hfR⟩ :=
    exists_fineIntertwiner_of_parabolic φ hφ M R hM hb hβ hR hRM hMR hper h₀R aR hV hrM hsM qM
      hrR hsR qR hbR πAut hNestedInd hNestedTransfer ψ hψ hnestR θM hθM θR hθR hagreeMR
      ηM hηM ηR hηR κM' hκM' fP hfP
  exact jacquet_of_separatedFactors betaExtensionTwist hn ψ hψ R hrR hsR qR θR hθR ηR hηR κR hκR
    ξR hξRsm hξRtriv π fR hfR aR eξR j hj₀ hj hsep

end Langlands.BushnellKutzko.SplitTypeJacquet
