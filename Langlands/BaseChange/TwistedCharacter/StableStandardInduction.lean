import Langlands.BaseChange.TwistedCharacter.StableLanglandsData
import Langlands.Representation.Induction.BinaryProduct
import Langlands.Representation.Induction.BlockInducingRecovery
import Langlands.Representation.Induction.Equivalences
import Langlands.Representation.Smooth.SmallRealizationProof

/-! # Stable blocks and small inducing data for σ-stable standard modules -/

noncomputable section

namespace Langlands.BaseChange

open CategoryTheory Classification GeneralLinear PadicField.TopologicalData TopologicalSpace

universe u v w z

variable {F : Type u} [Field F] [TopologicalSpace F] {p : ℕ} [Fact p.Prime]
  {E : PadicField.{v} p} [Algebra F E.Carrier] (T : E.TopologicalData)
  (hModule : letI := T.topology; IsModuleTopology F E.Carrier)
  (σ : E.Carrier ≃ₐ[F] E.Carrier) {n : ℕ}

include hModule

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- A tempered Langlands datum with σ-stable irreducible head has σ-stable blocks. -/
theorem isSigmaStable_blocks_of_langlandsHead (hn : 0 < n)
    (d : T.TemperedLanglandsDatum.{max v z} n)
    (π : letI := T.topology; SmoothRep.{0,v,max v z} ℂ (GeneralLinear n E.Carrier))
    (hd : d.IsLanglandsHead π)
    (hσ : letI := T.topology; IsSigmaStable σ n π.representation) :
    letI := T.topology
    ∀ i, IsSigmaStable σ (d.shape.size i) (d.blocks i).representation := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := hModule
  let d' := entrywisePullbackLanglandsDatum T hModule σ d
  let π' := SmoothRep.pullback (entrywiseContinuousAut σ n) π
  have hd' : d'.IsLanglandsHead π' :=
    (hd.comp_mulEquiv (entrywiseAut σ n)).of_equiv
      (entrywisePullbackStandardModuleEquiv T hModule σ d).symm
  obtain ⟨A⟩ := hσ
  let iso : π ≅ π' := SmoothRep.mkIso A
  obtain ⟨a, _, hb⟩ := glRegularLanglandsDataUniqueness.{v,z} p E T n hn d d' π π'
    hd.isLanglandsQuotient hd'.isLanglandsQuotient ⟨iso⟩
  change Fin d.shape.length ≃o Fin d.shape.length at a
  have ha : a = OrderIso.refl _ := Subsingleton.elim _ _
  subst a
  intro i
  obtain ⟨eᵢ⟩ := (hb i).2
  exact ⟨SmoothRep.equivOfIso eᵢ⟩

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- An irreducible admissible normalized product of smooth σ-stable blocks
is an ordinary induction from smooth σ-stable Levi data in any carrier universe. -/
theorem exists_small_stable_levi_of_normalizedProductEquiv
    (B : BlockShape n) {V : Fin B.length → Type z}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) E.Carrier) (V i))
    (hsm : letI := T.topology; ∀ i, IsSmooth (ρ i))
    (hσ : ∀ i, IsSigmaStable σ (B.size i) (ρ i))
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear n E.Carrier) W)
    (hτ : letI := T.topology; IsAdmissible τ) (hirr : τ.IsIrreducible)
    (e : τ.Equiv (T.normalizedProductInduced B ρ)) :
    letI := T.topology
    letI := T.localField
    letI := T.valuativeRel
    ∃ (X : Type w) (_ : AddCommGroup X) (_ : Module ℂ X)
      (Ξ : Representation ℂ (B.Levi E.Carrier) X),
      IsSmooth Ξ ∧ IsLeviSigmaStable σ B Ξ ∧
        Nonempty (τ.Equiv (Induction.smoothInduced (B.parabolic E.Carrier)
          (Ξ.comp (B.leviProjection E.Carrier)))) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := hModule
  let χ := T.leviHalfModulus B
  let Ξ := B.blockTensor ρ
  let Ξ' := twist χ Ξ
  have hχ (m : B.Levi E.Carrier) : χ (leviAut σ B m) = χ m := by
    apply Units.ext
    have hm : T.leviModulus B (leviAut σ B m) = T.leviModulus B m :=
      leviModulus_leviAut σ B m
    dsimp only [χ]
    rw [leviHalfModulus_apply, leviHalfModulus_apply, hm]
  let A := twistTwistedIntertwiner (leviAut σ B) χ hχ
    (leviTensorIntertwiner σ B (fun i => (hσ i).some))
  have hΞ : IsSmooth Ξ' :=
    (isSmooth_twist_iff χ Ξ (T.isOpen_ker_leviHalfModulus B)).mpr
      (FiniteTensor.isSmooth_external ρ hsm)
  let P := B.parabolic E.Carrier
  let p := B.leviProjection E.Carrier
  have e' : τ.Equiv (Induction.smoothInduced P (Ξ'.comp p)) := by
    refine e.trans (Induction.smoothInducedEquiv P (equivOfRepresentationEq ?_))
    rw [twist_comp]
    rfl
  have hΞirr := (B.isIrreducible_isAdmissible_of_smoothInduced hΞ
    ((CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e').mp hirr)
    ((isAdmissible_iff_of_equiv e').mp hτ)).1
  let (i : Fin B.length) : SecondCountableTopology (GeneralLinear (B.size i) E.Carrier) :=
    T.generalLinearSecondCountableTopology _
  let : SeparableSpace (B.Levi E.Carrier) := inferInstanceAs
    (SeparableSpace (∀ i : Fin B.length, GeneralLinear (B.size i) E.Carrier))
  obtain ⟨Ξsmall, _, ⟨esmall⟩⟩ := exists_irreducible_smoothRep_equiv_of_separable.{v,z,w}
    (SmoothRep.of Ξ' hΞ) hΞirr
  refine ⟨Ξsmall, inferInstance, inferInstance, Ξsmall.representation, Ξsmall.isSmooth,
    ⟨esmall.symm.trans (A.trans (BinaryTensor.compEquiv esmall (leviAut σ B).toMonoidHom))⟩, ?_⟩
  exact ⟨e'.trans (Induction.smoothInducedEquiv P (BinaryTensor.compEquiv esmall p))⟩

end Langlands.BaseChange
