import Langlands.BaseChange.AssociatedLeviInducedTrace
import Langlands.BaseChange.TwistedLeviAssociatedInductionStatement
import Langlands.BaseChange.TwistedLeviInductionFiniteLength
import Langlands.BaseChange.TwistedCharacter.Devissage
import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.TwistedLeviInductionTransferProof
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Classification.NestedInductionProof
import Langlands.Representation.Aubert.RefinementCuts

/-! # Twisted traces of associated relative inductions of finite-length coefficients -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric Induction MeasureTheory HarmonicAnalysis CuspidalSupport
  Classification

universe u v z

section Pullback

variable {H G : Type*} [Group H] [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- A twisting isomorphism for an automorphism `θG` pulls back to one for `θH`
along a homomorphism that intertwines `θH` with `θG`. The underlying linear
equivalence is unchanged. -/
def compTwistingEquiv (f : H →* G) (θH : H ≃* H) (θG : G ≃* G)
    (hf : ∀ h, f (θH h) = θG (f h)) {ρ : Representation ℂ G X}
    (A : ρ.Equiv (ρ.comp θG.toMonoidHom)) :
    Representation.Equiv (ρ.comp f) ((ρ.comp f).comp θH.toMonoidHom) :=
  Representation.Equiv.mk A.toLinearEquiv fun h => by
    change A.toLinearMap ∘ₗ ρ (f h) = ρ (f (θH h)) ∘ₗ A.toLinearMap
    rw [hf]
    exact A.isIntertwining' (f h)

end Pullback

section Conjugation

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] (σ : E ≃ₐ[F] E)
  {n : ℕ} {M N : BlockShape n} {w : Equiv.Perm (Fin n)}

/-- Inverse Levi conjugation by a permutation matrix commutes with the entrywise
action of `σ`, because permutation matrices have entries `0` and `1`. -/
theorem leviConjugation_symm_leviAut (hw : ConjugatesLevi (F := E) M N w) (m : N.Levi E) :
    (leviConjugation M N w hw).symm (leviAut σ N m) =
      leviAut σ M ((leviConjugation M N w hw).symm m) := by
  apply M.leviEmbedding_injective E
  rw [leviConjugation_symm_embedding, ← entrywiseAut_leviEmbedding,
    ← entrywiseAut_leviEmbedding, leviConjugation_symm_embedding]
  simp only [map_mul, map_inv, entrywiseAut_permutation]

end Conjugation

section Modulus

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  (σ : E ≃ₐ[F] E) {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

/-- The entrywise action in the flattened Levi coordinates agrees with the
entrywise action in the containing Levi. -/
private theorem flattenedLeviEquiv_leviAut_val (m : (B.flatten S).Levi E) :
    (flattenedLeviEquiv E B S (leviAut σ (B.flatten S) m)).val =
      leviAut σ B (flattenedLeviEquiv E B S m).val := by
  apply B.leviEmbedding_injective E
  rw [flattenedLeviEquiv_embedding, ← entrywiseAut_leviEmbedding,
    ← entrywiseAut_leviEmbedding, flattenedLeviEquiv_embedding]

end Modulus

section PadicModulus

variable {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} (T : D.TopologicalData)
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  {F : Type u} [Field F] [TopologicalSpace F] [Algebra F D.Carrier]

/-- The supplied p-adic Levi modulus is invariant under the entrywise action. -/
private theorem leviModulus_leviAut_padic :
    letI := T.topology
    ∀ [IsModuleTopology F D.Carrier] (σ : D.Carrier ≃ₐ[F] D.Carrier) (C : BlockShape n)
      (m : C.Levi D.Carrier), T.leviModulus C (leviAut σ C m) = T.leviModulus C m := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ σ C m
  change (LocalFieldData.ofInstances D.Carrier).leviModulus C (leviAut σ C m) =
    (LocalFieldData.ofInstances D.Carrier).leviModulus C m
  exact leviModulus_leviAut σ C m

/-- The relative half modulus in the flattened coordinates is invariant under
the entrywise action. -/
private theorem relativeLeviHalfModulus_leviAut :
    letI := T.topology
    ∀ [IsModuleTopology F D.Carrier] (σ : D.Carrier ≃ₐ[F] D.Carrier)
      (m : (B.flatten S).Levi D.Carrier),
      relativeLeviHalfModulus T B S (leviAut σ (B.flatten S) m) =
        relativeLeviHalfModulus T B S m := by
  let := T.topology
  intro _ σ m
  let e := flattenedLeviEquiv D.Carrier B S
  have h₁ := NestedInductionProof.leviModulus_flatten T B S (e (leviAut σ (B.flatten S) m))
  have h₂ := NestedInductionProof.leviModulus_flatten T B S (e m)
  rw [e.symm_apply_apply, leviModulus_leviAut_padic T σ (B.flatten S),
    flattenedLeviEquiv_leviAut_val, leviModulus_leviAut_padic T σ B] at h₁
  rw [e.symm_apply_apply] at h₂
  have hδ : T.refinedLeviModulus B S (e (leviAut σ (B.flatten S) m)) =
      T.refinedLeviModulus B S (e m) := mul_left_cancel (h₁.trans h₂.symm)
  apply Units.ext
  change (T.refinedLeviHalfModulus B S (e (leviAut σ (B.flatten S) m)) : ℂ) =
    (T.refinedLeviHalfModulus B S (e m) : ℂ)
  rw [T.refinedLeviHalfModulus_apply, T.refinedLeviHalfModulus_apply, hδ]

end PadicModulus

set_option maxHeartbeats 1600000 in
/-- Associated normalized relative inductions of a finite-length admissible σ-pair
have equal twisted distributions, given local integrability of twisted
characters in the induced carrier universe. -/
theorem twistedLeviAssociatedInduction_of_localIntegrability
    (hDensity : TwistedCharacterLocalIntegrabilityStatement.{u,v,max v z}) :
    TwistedLeviAssociatedInductionStatement.{u,v,z} := by
  intro F _ _ _ _ _ p _ D _ T
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  intro _ σ l hE n B Q S w hwB hw _ mB hBor
  obtain rfl : mB = borel _ := hBor.measurable_eq
  intro μ _ V _ _ M N ρ hρ hfin a e ξ ψ I J b c hb hc hI hJ
  classical
  let : MeasurableSpace (B.Levi D.Carrier) := borel _
  have : BorelSpace (B.Levi D.Carrier) := ⟨rfl⟩
  have : Module.Finite F D.Carrier := hE.1
  have : T2Space (B.Levi D.Carrier) := levi_t2Space_of_finite F D.Carrier B
  have : LocallyCompactSpace (B.Levi D.Carrier) :=
    levi_locallyCompactSpace_of_finite F D.Carrier B
  let : MeasurableSpace (M.Levi D.Carrier) := borel _
  have : BorelSpace (M.Levi D.Carrier) := ⟨rfl⟩
  let : MeasurableSpace (N.Levi D.Carrier) := borel _
  have : BorelSpace (N.Levi D.Carrier) := ⟨rfl⟩
  have : T2Space (M.Levi D.Carrier) := levi_t2Space_of_finite F D.Carrier M
  have : LocallyCompactSpace (M.Levi D.Carrier) :=
    levi_locallyCompactSpace_of_finite F D.Carrier M
  have : TotallyDisconnectedSpace (M.Levi D.Carrier) :=
    levi_totallyDisconnectedSpace_of_finite F D.Carrier M
  have : T2Space (N.Levi D.Carrier) := levi_t2Space_of_finite F D.Carrier N
  have : LocallyCompactSpace (N.Levi D.Carrier) :=
    levi_locallyCompactSpace_of_finite F D.Carrier N
  have : TotallyDisconnectedSpace (N.Levi D.Carrier) :=
    levi_totallyDisconnectedSpace_of_finite F D.Carrier N
  let χQ := relativeLeviHalfModulus T B Q
  let χS := relativeLeviHalfModulus T B S
  have hχQ : IsOpen (χQ.ker : Set (M.Levi D.Carrier)) := isOpen_ker_relativeLeviHalfModulus T B Q
  have hχS : IsOpen (χS.ker : Set (N.Levi D.Carrier)) := isOpen_ker_relativeLeviHalfModulus T B S
  have hMB : M.parabolic D.Carrier ≤ B.parabolic D.Carrier :=
    Aubert.parabolic_le_of_cuts_subset (Aubert.cuts_subset_flatten B Q)
  have hNB : N.parabolic D.Carrier ≤ B.parabolic D.Carrier :=
    Aubert.parabolic_le_of_cuts_subset (Aubert.cuts_subset_flatten B S)
  let e' : N.Levi D.Carrier ≃ₜ* M.Levi D.Carrier := (leviConjugationContinuous w hw).symm
  let νN : Measure (N.Levi D.Carrier) := Measure.haar
  let νM : Measure (M.Levi D.Carrier) := νN.map e'
  have : νM.IsHaarMeasure := e'.isHaarMeasure_map νN
  obtain ⟨CTM, hCTM⟩ := twistedLeviInductionTransfer.{u,v,z} F D.Carrier σ l n hE B M hMB μ νM
  obtain ⟨CTN, hCTN⟩ := twistedLeviInductionTransfer.{u,v,z} F D.Carrier σ l n hE B N hNB μ νN
  let X : SchwartzBruhat (B.Levi D.Carrier) →ₗ[ℂ] SchwartzBruhat (M.Levi D.Carrier) :=
    characterMultiplyTest χQ hχQ ∘ₗ CTM
  let Y : SchwartzBruhat (B.Levi D.Carrier) →ₗ[ℂ] SchwartzBruhat (M.Levi D.Carrier) :=
    (Hecke.TestFunction.pullback e'.symm.toHomeomorph).toLinearMap ∘ₗ
      characterMultiplyTest χS hχS ∘ₗ CTN
  -- The induced trace from `M` is the coefficient trace composed with `X`.
  have hX : ∀ (V' : Type z) [AddCommGroup V'] [Module ℂ V']
      (ρ' : Representation ℂ (M.Levi D.Carrier) V') (hρ' : IsAdmissible ρ')
      (a' : ρ'.Equiv (ρ'.comp (leviAut σ M).toMonoidHom))
      (b' : (twist χQ ρ').Equiv ((twist χQ ρ').comp (leviAut σ M).toMonoidHom)),
      (∀ x, b' x = a' x) →
      ∀ hI' : IsAdmissible (smoothInduced (relParabolic D.Carrier B M)
        ((twist χQ ρ').comp (relProjection D.Carrier B M))),
      twistedDistribution μ _ hI' (relInducedSigmaIntertwiner σ B M (twist χQ ρ') b').toLinearMap =
        twistedDistribution νM ρ' hρ' a'.toLinearMap ∘ₗ X := by
    intro V' _ _ ρ' hρ' a' b' hb' hI'
    have hξ' : IsAdmissible (twist χQ ρ') := (isAdmissible_twist_iff χQ ρ' hχQ).mpr hρ'
    rw [← hCTM V' (twist χQ ρ') hξ' b' hI']
    have hbl : b'.toLinearMap = a'.toLinearMap := LinearMap.ext hb'
    rw [hbl, twistedDistribution_twist_eq_comp νM ρ' hρ' a'.toLinearMap χQ hχQ hξ']
    rfl
  -- The induced trace from `N` is the coefficient trace composed with `Y`.
  have hY : ∀ (V' : Type z) [AddCommGroup V'] [Module ℂ V']
      (ρ' : Representation ℂ (M.Levi D.Carrier) V') (hρ' : IsAdmissible ρ')
      (a' : ρ'.Equiv (ρ'.comp (leviAut σ M).toMonoidHom))
      (c' : (twist χS (ρ'.comp e.symm.toMonoidHom)).Equiv
        ((twist χS (ρ'.comp e.symm.toMonoidHom)).comp (leviAut σ N).toMonoidHom)),
      (∀ x, c' x = a' x) →
      ∀ hJ' : IsAdmissible (smoothInduced (relParabolic D.Carrier B N)
        ((twist χS (ρ'.comp e.symm.toMonoidHom)).comp (relProjection D.Carrier B N))),
      twistedDistribution μ _ hJ'
          (relInducedSigmaIntertwiner σ B N (twist χS (ρ'.comp e.symm.toMonoidHom)) c').toLinearMap =
        twistedDistribution νM ρ' hρ' a'.toLinearMap ∘ₗ Y := by
    intro V' _ _ ρ' hρ' a' c' hc' hJ'
    have hψ0 : IsAdmissible (ρ'.comp e.symm.toMonoidHom) :=
      isAdmissible_comp_continuousMulEquiv ρ' e' hρ'
    have hψ' : IsAdmissible (twist χS (ρ'.comp e.symm.toMonoidHom)) :=
      (isAdmissible_twist_iff χS _ hχS).mpr hψ0
    rw [← hCTN V' _ hψ' c' hJ']
    have hcl : c'.toLinearMap = a'.toLinearMap := LinearMap.ext hc'
    rw [hcl, twistedDistribution_twist_eq_comp νN _ hψ0 a'.toLinearMap χS hχS hψ']
    apply LinearMap.ext
    intro f
    exact twistedDistribution_comp_equiv e' νN ρ' hρ' hψ0 a'.toLinearMap _
  -- Distributions on `M` whose two pullbacks agree.
  let L : Submodule ℂ (Distribution (M.Levi D.Carrier)) :=
    { carrier := {Θ | Θ ∘ₗ X = Θ ∘ₗ Y}
      add_mem' := fun {Θ₁ Θ₂} h₁ h₂ => by
        change (Θ₁ + Θ₂) ∘ₗ X = (Θ₁ + Θ₂) ∘ₗ Y
        rw [LinearMap.add_comp, LinearMap.add_comp]
        exact congrArg₂ (· + ·) h₁ h₂
      zero_mem' := by
        change (0 : Distribution (M.Levi D.Carrier)) ∘ₗ X = 0 ∘ₗ Y
        rw [LinearMap.zero_comp, LinearMap.zero_comp]
      smul_mem' := fun r Θ h => by
        change (r • Θ) ∘ₗ X = (r • Θ) ∘ₗ Y
        rw [LinearMap.smul_comp, LinearMap.smul_comp]
        exact congrArg (r • ·) h }
  have hmem : twistedDistribution νM ρ hρ a.toLinearMap ∈ L := by
    refine twistedDistribution_mem_of_finiteLength.{v,z} νM (leviAut σ M) L
      (SmoothRep.of ρ hρ.1) hρ hfin a ?_
    intro D' hD hirr _ A'
    have hχQσ : ∀ m, χQ (leviAut σ M m) = χQ m := relativeLeviHalfModulus_leviAut T B Q σ
    have hχSσ : ∀ m, χS (leviAut σ N m) = χS m := relativeLeviHalfModulus_leviAut T B S σ
    let b' := twistTwistedIntertwiner (leviAut σ M) χQ hχQσ A'
    let c₀ := compTwistingEquiv e.symm.toMonoidHom (leviAut σ N) (leviAut σ M)
      (leviConjugation_symm_leviAut σ hw) A'
    let c' := twistTwistedIntertwiner (leviAut σ N) χS hχSσ c₀
    have hD' : IsAdmissible D'.representation := hD
    have hI' := relInduced_isAdmissible hMB _ ((isAdmissible_twist_iff χQ _ hχQ).mpr hD')
    have hJ' := relInduced_isAdmissible hNB _ ((isAdmissible_twist_iff χS _ hχS).mpr
      (isAdmissible_comp_continuousMulEquiv D'.representation e' hD'))
    have heq := twistedDistribution_associatedInduction_of_irreducible hDensity F p D T σ l hE
      n B Q S w hwB hw μ D' D'.representation hD' hirr A' b' c' (fun _ => rfl) (fun _ => rfl)
      hI' hJ'
    change twistedDistribution νM D'.representation hD' A'.toLinearMap ∘ₗ X =
      twistedDistribution νM D'.representation hD' A'.toLinearMap ∘ₗ Y
    rw [← hX D' D'.representation hD' A' b' (fun _ => rfl) hI',
      ← hY D' D'.representation hD' A' c' (fun _ => rfl) hJ']
    exact heq
  have hmem' : twistedDistribution νM ρ hρ a.toLinearMap ∘ₗ X =
      twistedDistribution νM ρ hρ a.toLinearMap ∘ₗ Y := hmem
  calc
    twistedDistribution μ I hI (relInducedSigmaIntertwiner σ B M ξ b).toLinearMap =
        twistedDistribution νM ρ hρ a.toLinearMap ∘ₗ X := hX V ρ hρ a b hb hI
    _ = twistedDistribution νM ρ hρ a.toLinearMap ∘ₗ Y := hmem'
    _ = twistedDistribution μ J hJ (relInducedSigmaIntertwiner σ B N ψ c).toLinearMap :=
      (hY V ρ hρ a c hc hJ).symm

end Langlands.BaseChange.TwistedLeviPaleyWiener
