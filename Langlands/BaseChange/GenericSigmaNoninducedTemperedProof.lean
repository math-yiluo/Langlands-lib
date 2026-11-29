import Langlands.BaseChange.GenericSigmaNoninducedTemperedStatement
import Langlands.BaseChange.TwistedCharacter.SingleBlockTempered
import Langlands.BaseChange.TwistedCharacter.StableStandardInduction
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Classification.GenericSegmentProductExhaustionProof
import Langlands.Representation.Classification.OrderedMultisegmentHeadReduction
import Langlands.Representation.Classification.OrderedSegmentSquareIntegrableConversionProof
import Langlands.Representation.Classification.SquareIntegrableEqualExponentGroupingProof

/-! # Temperedness of a generic σ-stable representation with no proper stable induction -/

noncomputable section

namespace Langlands.BaseChange

open CategoryTheory Classification GeneralLinear PadicField.TopologicalData

universe u v uW

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- A generic σ-stable representation with unitary central character is tempered
under the stated non-induction hypothesis. -/
theorem genericSigmaNoninducedTempered : GenericSigmaNoninducedTemperedStatement.{u,v,uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l r hE
  let : Module.Finite F E := hE.1
  let := generalLinear_t2Space_of_finite F E (r + 1)
  let := generalLinear_locallyCompactSpace_of_finite F E (r + 1)
  let := generalLinear_totallyDisconnectedSpace_of_finite F E (r + 1)
  intro W _ _ τ hτ ψ hg χ hχ hunit hσ hno
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  let K := CharZeroLocalField.padicField E
  let T : K.TopologicalData := CharZeroLocalField.topologicalData E
  let := T.topology
  let : Algebra F K.Carrier := ‹Algebra F E›
  have hModule : letI := T.topology; IsModuleTopology F K.Carrier := ‹IsModuleTopology F E›
  have hn : 0 < r + 1 := Nat.succ_pos r
  let τ₀ := SmoothRep.of τ hτ.1
  let π := τ₀.universeLift.{v}
  let e₀ := τ₀.universeLiftEquiv.{v}
  have hπ : Whittaker.IsGeneric ψ r π.representation :=
    (Whittaker.isGeneric_iff_of_equiv ψ r e₀).mp hg
  obtain ⟨a, hheads, hunlinked, ⟨e₁⟩⟩ :=
    (genericSegmentProductExhaustion.{v,uW} T ψ r π).mp hπ
  have horder : a.IsPrecedenceOrdered := by
    intro i j _ hprecede
    exact hunlinked _ (by simp [SegmentProductDatum.multisegment])
      _ (by simp [SegmentProductDatum.multisegment]) hprecede.isLinked
  obtain ⟨b, ⟨e₂⟩, _⟩ :=
    orderedSegmentSquareIntegrableConversion.{v,uW} K T (r + 1) hn a horder hheads
  obtain ⟨_, d, _, _, _, _, _, ⟨e₃⟩⟩ :=
    squareIntegrableEqualExponentGrouping.{v,uW} K T (r + 1) hn b
  let ed := SmoothRep.equivOfIso (e₁ ≪≫ e₂ ≪≫ e₃)
  let e : τ.Equiv d.standardModule.representation := e₀.trans ed
  have hpos : 0 < d.shape.length := by
    by_contra! h
    have hz : d.shape.length = 0 := Nat.eq_zero_of_le_zero h
    let : IsEmpty (Fin d.shape.length) := ⟨fun i => Fin.elim0 (Fin.cast hz i)⟩
    have hsum := d.shape.sum_eq
    simp at hsum
  have hsingle : d.shape.length = 1 := by
    by_contra h
    have hproper : 2 ≤ d.shape.length := by omega
    have hd : d.IsLanglandsHead π :=
      (isIrreducibleHead_self π.representation hπ.1).of_equiv ed
    obtain ⟨A⟩ := hσ
    have hπσ : IsSigmaStable σ (r + 1) π.representation :=
      ⟨e₀.symm.trans (A.trans (BinaryTensor.compEquiv e₀ (entrywiseAut σ (r + 1)).toMonoidHom))⟩
    have hblocks := isSigmaStable_blocks_of_langlandsHead T hModule σ hn d π hd hπσ
    let R (i : Fin d.shape.length) := (T.twistedBlocks d.shape d.blocks d.exponent i).representation
    have hR (i : Fin d.shape.length) : IsSmooth (R i) :=
      (T.twistedBlocks d.shape d.blocks d.exponent i).isSmooth
    have hRσ (i : Fin d.shape.length) : IsSigmaStable σ (d.shape.size i) (R i) :=
      ⟨twistTwistedIntertwiner (entrywiseAut σ (d.shape.size i))
        (T.determinantPowerCharacter (d.shape.size i) (d.exponent i))
        (determinantPowerCharacter_entrywiseAut T hModule σ _ _) (hblocks i).some⟩
    obtain ⟨X, addX, modX, Ξ, hsm, hstable, ⟨eX⟩⟩ :=
      exists_small_stable_levi_of_normalizedProductEquiv T hModule σ d.shape R hR hRσ
        τ hτ hg.1 e
    exact (@hno d.shape hproper X addX modX Ξ hsm hstable).false eX
  have hess : T.IsEssentiallyTempered τ :=
    (T.isEssentiallyTempered_iff_of_equiv e).mpr
      (singleBlockStandard_isEssentiallyTempered T d hsingle)
  exact (isTemperedRep_iff_isTempered T τ).mpr
    (isTempered_of_essentiallyTempered_of_unitaryCentralCharacter T hn τ
      (FiniteIndexRestriction.exists_ne_zero τ hg.1) hess χ hχ hunit)

end Langlands.BaseChange
