import Langlands.BaseChange.CyclicInductionKappaEllipticGenericTemperedStatement
import Langlands.BaseChange.CyclicInductionInducedIntertwiner
import Langlands.BaseChange.InducedKappaTwistedTraceDecompositionReduction
import Langlands.BaseChange.TwistedCharacter.CharacterInducedVanishing
import Langlands.BaseChange.TwistedCharacter.DeterminantTwistTraceFamily
import Langlands.BaseChange.TwistedCharacter.SingleBlockTempered
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Classification.GenericSegmentProductExhaustionProof
import Langlands.Representation.Classification.OrderedMultisegmentHeadReduction
import Langlands.Representation.Classification.OrderedSegmentSquareIntegrableConversionProof
import Langlands.Representation.Classification.SquareIntegrableEqualExponentGroupingProof
import Langlands.Representation.Induction.CharacterVanishing
import Langlands.Representation.Unitary.CentralCharacterProof

/-! # Temperedness of generic unitarizable representations with an elliptic κ-twisted trace -/

noncomputable section

namespace Langlands.BaseChange

open CategoryTheory Classification GeneralLinear HarmonicAnalysis Induction MeasureTheory
open PadicField.TopologicalData Langlands.JacquetLanglands

universe u v uV

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem generic_tempered_of_kappaElliptic
    {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p} (T : K.TopologicalData) (n : ℕ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    haveI := T.generalLinearTopologicalGroup n
    ∀ [T2Space (GeneralLinear n K.Carrier)] [LocallyCompactSpace (GeneralLinear n K.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n K.Carrier)]
      [MeasurableSpace (GeneralLinear n K.Carrier)] [BorelSpace (GeneralLinear n K.Carrier)]
      (κ : K.Carrierˣ →* Circle), Continuous κ →
      ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (GeneralLinear n K.Carrier) V) (hπ : IsAdmissible π)
        (A : Module.End ℂ V), π.IsIrreducible → IsUnitarizable π →
        (∃ (r : ℕ) (hr : r + 1 = n) (ψ : UnitaryAdditiveCharacter K.Carrier),
          Whittaker.IsGeneric ψ r
            (π.comp (GeneralLinear.reindex (R := K.Carrier) (finCongr hr)).toMonoidHom)) →
        IsKappaIntertwiner κ π A →
        ∀ (μ : Measure (GeneralLinear n K.Carrier)) [μ.IsHaarMeasure]
          (f : SchwartzBruhat (GeneralLinear n K.Carrier)),
          IsEllipticSupported (f : GeneralLinear n K.Carrier → ℂ) →
          twistedDistribution μ π hπ A f ≠ 0 → IsTemperedRep π := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup n
  intro hT2 hLC hTD mG bG κ hκ V _ _ π hπ A hirr hu hg hA
  obtain ⟨r, hr, ψ, hg⟩ := hg
  subst n
  rw [reindex_finCongr_rfl] at hg
  change Whittaker.IsGeneric ψ r π at hg
  intro μ _ f hell hne
  let := T.generalLinearTopologicalGroup (r + 1)
  let hn : 0 < r + 1 := Nat.succ_pos r
  let π₀ := SmoothRep.of π hπ.1
  let τ := π₀.universeLift.{u}
  let e₀ := π₀.universeLiftEquiv.{u}
  have hτ : Whittaker.IsGeneric ψ r τ.representation :=
    (Whittaker.isGeneric_iff_of_equiv ψ r e₀).mp hg
  obtain ⟨a, hheads, hunlinked, ⟨e₁⟩⟩ :=
    (genericSegmentProductExhaustion.{u,uV} T ψ r τ).mp hτ
  have horder : a.IsPrecedenceOrdered := by
    intro i j _ hprecede
    exact hunlinked _ (by simp [SegmentProductDatum.multisegment])
      _ (by simp [SegmentProductDatum.multisegment]) hprecede.isLinked
  obtain ⟨b, ⟨e₂⟩, _⟩ :=
    orderedSegmentSquareIntegrableConversion.{u,uV} K T (r + 1) hn a horder hheads
  obtain ⟨_, d, _, _, _, _, _, ⟨e₃⟩⟩ :=
    squareIntegrableEqualExponentGrouping.{u,uV} K T (r + 1) hn b
  let ed := SmoothRep.equivOfIso (e₁ ≪≫ e₂ ≪≫ e₃)
  let e : π.Equiv d.standardModule.representation := e₀.trans ed
  have hV := FiniteIndexRestriction.exists_ne_zero π hirr
  have hpos : 0 < d.shape.length := by
    by_contra! h
    have hz : d.shape.length = 0 := Nat.eq_zero_of_le_zero h
    let : IsEmpty (Fin d.shape.length) := ⟨fun i => Fin.elim0 (Fin.cast hz i)⟩
    have hsum := d.shape.sum_eq
    simp at hsum
  have hsingle : d.shape.length = 1 := by
    by_contra h
    have hproper : 1 < d.shape.length := by omega
    have hχ : IsOpen ((Circle.toUnits.comp κ).ker : Set K.Carrierˣ) := by
      convert (isLocallyConstant_circleCharacter κ hκ).isOpen_fiber (1 : ℂ) using 1
      ext x
      exact Units.val_eq_one.symm
    let χ : SmoothCharacter ℂ K.Carrierˣ := ⟨Circle.toUnits.comp κ, hχ⟩
    have hχu (x : K.Carrierˣ) : ‖(χ.toMonoidHom x : ℂ)‖ = 1 := Circle.norm_coe (κ x)
    let χn := smoothDeterminantCharacter T χ (r + 1)
    have hχn0 (g : GeneralLinear (r + 1) K.Carrier) : (χn g : ℂ) ≠ 0 := (χn g).ne_zero
    let Aπ : (twist χn π).IntertwiningMap π :=
      A.intertwiningMap_of_isIntertwiningMap _ _ fun g x => by
        change A ((χn g : ℂ) • π g x) = π g (A x)
        rw [map_smul]
        exact (LinearMap.congr_fun (hA.2 g) x).symm
    let eAπ := Aπ.ofBijective
      (@bijective_of_character_twisted _ _ _ _ _ π hirr _ hχn0 A hA.1 hA.2)
    let Aτ := ((twistEquiv χn e₀).symm.trans eAπ).trans e₀
    have hd : d.IsLanglandsHead τ :=
      (isIrreducibleHead_self τ.representation hτ.1).of_equiv ed
    let d' := determinantTwistLanglandsDatum T χ hχu d
    let τ' := τ.twist χn (isOpen_ker_smoothDeterminantCharacter T χ (r + 1))
    have hd' : d'.IsLanglandsHead τ' :=
      ((isIrreducibleHead_twist_iff χn
        d.standardModule.representation τ.representation).mpr hd).of_equiv
        (determinantTwistStandardModuleEquiv T χ hχu d).symm
    have hblocks (i : Fin d.shape.length) :
        Nonempty ((twist (smoothDeterminantCharacter T χ (d.shape.size i))
          (d.blocks i).representation).Equiv (d.blocks i).representation) := by
      let aτ : τ ≅ τ' := SmoothRep.mkIso Aτ.symm
      obtain ⟨j, _, hj⟩ := glRegularLanglandsDataUniqueness.{u,uV} _ K T (r + 1) hn d d' τ τ'
        hd.isLanglandsQuotient hd'.isLanglandsQuotient ⟨aτ⟩
      change Fin d.shape.length ≃o Fin d.shape.length at j
      have heq : j = OrderIso.refl _ := Subsingleton.elim _ _
      subst j
      obtain ⟨ei⟩ := (hj i).2
      exact ⟨(SmoothRep.equivOfIso ei).symm⟩
    let Ai (i : Fin d.shape.length) := (hblocks i).some
    obtain ⟨B, hB⟩ := exists_standardCharacterTrace_eq_familyTrace T χ d μ Ai
    let hstd := temperedStandard_isAdmissible T d
    have hBzero : twistedDistribution μ d.standardModule.representation hstd B.toLinearMap f = 0 := by
      rw [DFunLike.congr_fun hB f]
      unfold characterFamilyTrace
      let C := d.shape
      let R (i : Fin C.length) := (d.blocks i).representation
      let δ := T.leviHalfModulus C
      let z (i : Fin C.length) := realPowerParameter T (d.exponent i)
      let η := leviUnramified K.Carrier C id z
      let Ξ := twist η (familyInducing C R δ)
      let P := C.parabolic K.Carrier
      let p := C.leviProjection K.Carrier
      let hχn := isOpen_ker_smoothDeterminantCharacter T χ (r + 1)
      let D := blockTwistTensor C R χ.toMonoidHom Ai
      let hD := blockTwistTensor_relation C R χ.toMonoidHom Ai δ η
      let : CompactSpace (LeftQuotient P) :=
        AllField.Parabolic.parabolicQuotientCompact K.Carrier (LocalFieldData.ofInstances K.Carrier) C
      refine twistedDistribution_smoothInduced_eq_zero_of_characterTwist μ P (Ξ.comp p)
        _ χn hχn D.toLinearMap _ (eval_inducedCharacterTwistEquiv P p Ξ χn hχn D hD) f ?_
      intro x y
      by_contra hy
      have hreg := hell _ hy
      apply hreg.conjugate_not_mem_parabolic C hproper x
      simp [mul_assoc]
    let Bπ := ((twistEquiv χn e).trans B).trans e.symm
    have hBπ : Bπ.toLinearMap ≠ 0 := by
      intro hz
      obtain ⟨x, hx⟩ := hV
      apply hx
      apply Bπ.toLinearEquiv.injective
      change Bπ.toLinearMap x = Bπ.toLinearMap 0
      simp [hz]
    obtain ⟨s, hs⟩ := exists_eq_smul_of_character_twisted π hπ hirr (fun g => (χn g : ℂ))
      hχn0 Bπ.toLinearMap A hBπ (rep_comp_characterTwistEquiv χn Bπ) hA.2
    have hconj : e.toLinearEquiv.conj Bπ.toLinearMap = B.toLinearMap := by
      ext x
      change e.toLinearEquiv (e.toLinearEquiv.symm (B.toLinearEquiv
        (e.toLinearEquiv (e.toLinearEquiv.symm x)))) = B.toLinearEquiv x
      simp only [LinearEquiv.apply_symm_apply]
    have htrace := twistedDistribution_eq_of_equivalent μ hπ hstd e Bπ.toLinearMap
    rw [hconj] at htrace
    apply hne
    rw [hs, twistedDistribution_smul, ← htrace]
    change s • twistedDistribution μ d.standardModule.representation hstd B.toLinearMap f = 0
    rw [hBzero, smul_zero]
  have hess : T.IsEssentiallyTempered π :=
    (T.isEssentiallyTempered_iff_of_equiv e).mpr
      (singleBlockStandard_isEssentiallyTempered T d hsingle)
  obtain ⟨ω⟩ := unitarizableCentralCharacter π hπ hirr hu
  exact (isTemperedRep_iff_isTempered T π).mpr
    (isTempered_of_essentiallyTempered_of_unitaryCentralCharacter T hn π hV hess
      ω.character ω.acts ω.norm_eq_one)

/-- In the cyclic induction setting, a generic unitarizable representation whose
`κ`-twisted trace is nonzero on an elliptically supported test function is tempered. -/
theorem cyclicInductionKappaEllipticGenericTempered :
    CyclicInductionKappaEllipticGenericTemperedStatement.{u,v,uV} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ d m hcyc hm κ hκ hnorm V _ _ π hπ A hirr hu hg hA
  let T := CharZeroLocalField.topologicalData F
  let mG : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  let := mG
  have bG : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  exact @generic_tempered_of_kappaElliptic.{u,uV}
    (CharZeroLocalField.residueChar F) _ (CharZeroLocalField.padicField F) T (m * d)
    (LocalFieldTopology.generalLinear_t2Space F (m * d))
    (LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d))
    (LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d))
    mG bG κ hκ V _ _ π hπ A hirr hu hg hA

end Langlands.BaseChange
