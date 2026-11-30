import Langlands.BaseChange.AssociatedLeviRegularData
import Langlands.BaseChange.AssociatedLeviTensorData
import Langlands.BaseChange.RegularLeviNormRepresentative
import Langlands.BaseChange.SharedInducedCharacterExpansionFromFormulas
import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.BaseChange.TwistedInducedCharacterFormula
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Regular values of associated twisted inductions -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear CuspidalSupport JacquetLanglands
open scoped BigOperators

universe u v z

/-- Normalized inductions of a tensor of irreducible σ-pairs and its Weyl
transport have a common twisted character value at every σ-regular point. -/
theorem exists_associatedInducedRegularValue
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (l n : ℕ) (hE : IsCyclicAlgebra σ l) (hn : 0 < n)
    {B C : BlockShape n} {w : Equiv.Perm (Fin n)} (hw : ConjugatesLevi (F := E) B C w)
    {W : Fin B.length → Type z} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (P : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (W i))
    (hP : ∀ i, IsAdmissible (P i)) (hPir : ∀ i, (P i).IsIrreducible)
    (A : ∀ i, SigmaIntertwiner σ (B.size i) (P i))
    (δ : GeneralLinear n E) (hδ : IsSigmaRegular σ l δ) :
    haveI := LocalFieldTopology.generalLinear_t2Space E n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
    let Q := associatedBlockRepresentation hw P
    let hQ : ∀ i, IsAdmissible (Q i) := fun i =>
      isAdmissible_comp_continuousMulEquiv _ (associatedBlockReindex hw i) (hP _)
    let A' := associatedBlockSigmaIntertwiner hw σ P A
    ∃ c : ℂ,
      HasTwistedCharacterValue ((LocalFieldData.ofInstances E).normalizedProductInduced B P)
        (isAdmissible_normalizedProductInduced B P hP)
        (inducedSigmaIntertwiner σ B A).toLinearMap δ c ∧
      HasTwistedCharacterValue ((LocalFieldData.ofInstances E).normalizedProductInduced C Q)
        (isAdmissible_normalizedProductInduced C Q hQ)
        (inducedSigmaIntertwiner σ C A').toLinearMap δ c := by
  classical
  intro Q hQ A'
  obtain ⟨γ, hnorm, hγ⟩ := hδ
  obtain ⟨k, m, hm⟩ := exists_isLeviClassSystem B hγ
  have hσ : σ ^ l = 1 := hE.pow_eq_one
  have hrep : ∀ j, ∃ (x : GeneralLinear n E) (d : B.Levi E),
      x⁻¹ * δ * entrywiseAut σ n x = B.leviEmbedding E d ∧
        ∀ i, cyclicNorm σ l (d i) = baseChange F E (B.size i) (m j i) ∧
          IsRegularSemisimple (m j i) := by
    intro j
    obtain ⟨x, hx⟩ := hm.1 j
    have ha : IsNormAssociated σ l δ (B.leviEmbedding F (m j)) := by
      have h := hnorm.twistedConj hσ 1 x
      rwa [inv_one, one_mul, map_one, mul_one, hx] at h
    have hr : IsRegularSemisimple (B.leviEmbedding F (m j)) :=
      hx ▸ isRegularSemisimple_conj hγ x
    exact regularLeviNormRepresentative F E σ l n hσ B (m j) δ ha hr
  choose x d hxd hdn using hrep
  have hB2 : ∀ i, T2Space (GeneralLinear (B.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_t2Space E (B.size i)
  have hBL : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size i)
  have hBT : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (B.size i)
  have hBS : ∀ i, SecondCountableTopology (GeneralLinear (B.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_secondCountableTopology E (B.size i)
  have hC2 : ∀ i, T2Space (GeneralLinear (C.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_t2Space E (C.size i)
  have hCL : ∀ i, LocallyCompactSpace (GeneralLinear (C.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_locallyCompactSpace E (C.size i)
  have hCT : ∀ i, TotallyDisconnectedSpace (GeneralLinear (C.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (C.size i)
  have hCS : ∀ i, SecondCountableTopology (GeneralLinear (C.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_secondCountableTopology E (C.size i)
  have hval : ∀ j i, ∃ b : ℂ, HasTwistedCharacterValue (P i) (hP i)
      (A i).toLinearMap (d j i) b := by
    intro j i
    have hreg : IsSigmaRegular σ l (d j i) :=
      ⟨m j i, ⟨1, by simpa only [inv_one, one_mul, mul_one] using (hdn j i).1⟩, (hdn j i).2⟩
    exact twistedCharacterRegularValues F E σ l (B.size i) hE (P i) (hP i) (hPir i) (A i)
      (d j i) hreg
  choose b hb using hval
  have hwF : ConjugatesLevi (F := F) B C w := conjugatesLevi_of_field hw
  let m' := fun j => leviConjugation B C w hwF (m j)
  let d' := fun j => leviConjugation B C w hw (d j)
  have hm' : IsLeviClassSystem C γ m' := hm.leviConjugation hwF
  have hd' (j : Fin k) :=
    exactNorm_leviConjugation σ hσ hw hwF (m := m j) ⟨x j, hxd j⟩ (fun i => (hdn j i).1)
  have hb' (j : Fin k) (i : Fin C.length) :
      HasTwistedCharacterValue (Q i) (hQ i) (A' i).toLinearMap
        (d' j i) (b j (associatedBlockIndex hw i)) := by
    apply HasTwistedCharacterValue.comp_equiv (associatedBlockReindex hw i)
    rw [associatedBlockReindex_apply]
    change HasTwistedCharacterValue (P _) (hP _) (A _).toLinearMap
      ((leviConjugation B C w hw).symm (leviConjugation B C w hw (d j)) _) _
    rw [MulEquiv.symm_apply_apply]
    exact hb j _
  let a := fun j => ∏ i, b j i
  have hL : ∀ j, HasTwistedCharacterValue (B.blockTensor P) (FiniteTensor.isAdmissible_external P hP)
      (leviTensorIntertwiner σ B A).toLinearMap (d j) (a j) := by
    intro j
    rw [leviTensorIntertwiner_toLinearMap]
    exact hasTwistedCharacterValue_external P hP (fun i => (A i).toLinearMap) (d j) (b j) (hb j)
  have hL' : ∀ j, HasTwistedCharacterValue (C.blockTensor Q) (FiniteTensor.isAdmissible_external Q hQ)
      (leviTensorIntertwiner σ C A').toLinearMap (d' j) (a j) := by
    intro j
    rw [leviTensorIntertwiner_toLinearMap]
    have hprod : (∏ i, b j (associatedBlockIndex hw i)) = a j := (associatedBlockIndex hw).prod_comp (b j)
    rw [← hprod]
    exact hasTwistedCharacterValue_external Q hQ (fun i => (A' i).toLinearMap) (d' j)
      (fun i => b j (associatedBlockIndex hw i)) (hb' j)
  have hQir : ∀ i, (Q i).IsIrreducible := fun i =>
    (isIrreducible_comp_continuousMulEquiv_iff _ (associatedBlockReindex hw i)).mpr (hPir _)
  refine ⟨∑ j, relativeDiscriminantWeight B (m j) * a j, ?_, ?_⟩
  · exact twistedInducedCharacterFormula F E σ l n hE hn B W P hP A hPir δ γ hnorm hγ k m hm d
      (fun j => ⟨⟨x j, hxd j⟩, fun i => (hdn j i).1⟩) a hL
  · have hweight (j : Fin k) : relativeDiscriminantWeight C (m' j) =
        relativeDiscriminantWeight B (m j) := by
      unfold relativeDiscriminantWeight
      rw [relativeParabolicDiscriminant_leviConjugation hwF]
    simpa only [hweight] using twistedInducedCharacterFormula F E σ l n hE hn C _ Q hQ A' hQir
      δ γ hnorm hγ k m' hm' d' hd' a hL'

end Langlands.BaseChange
