import Langlands.Global.GeneralLinearResidualDatumClearedOrigin
import Langlands.Global.AdelicIntertwiningIntegrability
import Langlands.Automorphic.CuspidalOperatorMultiplicityOneProof

/-! # Fixed sections of the equal-parameter interchange -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily StandardParabolicFamily AdelicBlockEisensteinGeometry
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis.Meromorphic
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open DatumGramContour
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {w : Equiv.Perm (Fin b)}
local notation "N" => (a + 1)
local notation "G" => groupScheme (Fin N) (CommRingCat.of F)
local notation "Ad" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "B" => cuspidalDatumShape d hd
local notation "J" => blockIndex F N B
local notation "I'" => blockIndex F N (Langlands.GeneralLinear.BlockShape.permute B (Equiv.symm w))
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "X" => ComplexCharacterParameter F P
local notation "Z" => (Fin b → ℂ)
local notation "E" => datumBlockEquiv F a d hd
local notation "V" => datumSquareForms F a d hd
local notation "hK" => isIwasawaCompact_p F N J
local notation "R₀" => rootPresentation (family F N) J
local notation "ρ" => MatrixRepresentation.standard (Fin N) (CommRingCat.of F)
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f

private theorem operator_add {v u : Ad → ℂ}
    (hv : v ∈ V) (hu : u ∈ V) :
    ∃ R : ℝ, ∀ s : Z, (R₀).IsRegularParameter
      ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
      (fam).maximalSplit.isSplitSubtorus.1 R ((E) s) →
      datumPermutationOperator F B w (v + u) s =
        datumPermutationOperator F B w v s + datumPermutationOperator F B w u s := by
  let hs := (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  have hρ : IsClosedSubgroup ρ := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  have hA := ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
  have hT := (fam).maximalSplit.isSplitSubtorus.1
  have hi := fun (f : Ad → ℂ) (hf : f ∈ V) => intertwiningIntegrability F G P ((fam).M J)
    ((fam).U J) ((fam).P I') ((fam).M I') ((fam).U I') ((fam).A J) ((fam).p J)
    ((fam).iU J) ((fam).l J) ((fam).a J) (R₀) hA hT ((fam).p I') ((fam).iU I')
    ((fam).l I') (datumBlockNormalizer B F w.symm).val (datumBlockConjugation F B w)
    (fam).connectedReductive ((fam).isUnipotentRadical J) ((fam).isCompatible I').parabolic
    ((fam).isUnipotentRadical I') ((fam).isCompatible I').levi
    ((fam).isIso_subgroupMultiplication_levi_radical I') (datumBlockConjugation_spec F B w)
    (standardCompactPoints F N) hK ρ hs (adelicDifferentialCommutator_of_smooth F G hs)
    f (standardCompactPoints_isMaximalCompact F N) hρ hf.1
  obtain ⟨R,hR⟩ := hi v hv
  obtain ⟨T,hT'⟩ := hi u hu
  refine ⟨max R T, fun s h => ?_⟩
  funext g
  have he := integral_add (hR ((E) s) (fun α hα => (le_max_left _ _).trans_lt (h α hα)) g)
    (hT' ((E) s) (fun α hα => (le_max_right _ _).trans_lt (h α hα)) g)
  simp only [Pi.add_apply, datumPermutationOperator, IsIwasawaCompact.intertwiningOperator,
    IsIwasawaCompact.intertwiningIntegral, ← mul_add]
  congr 1
  refine Eq.trans ?_ he
  congr 1
  funext x
  simp only [IsIwasawaCompact.intertwiningIntegrand, IsIwasawaCompact.parameterTwist,
    Pi.add_apply, add_mul, datumBlockEquiv_apply]

/-- Add the expansions on the intersection of their domains, allowing
an empty family of coefficients in either summand. -/
theorem HasSlotExpansion.add {v u v' u' : Ad → ℂ} {z : Z}
    (H : HasSlotExpansion F a d hd w v z u) (H' : HasSlotExpansion F a d hd w v' z u') :
    HasSlotExpansion F a d hd w (v + v') z (u + u') := by
  obtain ⟨hw,hz,hv,m,ψ,q,D,hψ,hD,hq,⟨T,hT⟩,he⟩ := H
  obtain ⟨_,_,hv',m',ψ',q',D',hψ',hD',hq',⟨T',hT'⟩,he'⟩ := H'
  obtain ⟨R,hR⟩ := operator_add (w := w) hv hv'
  let : FiniteDimensional ℂ X := EisensteinLine.finiteDimensional_parameters (R₀) (fam).connectedReductive
  obtain ⟨ho,hq₀⟩ := isMeromorphicInCoordinatesOn_iInter_fin hq
  obtain ⟨ho',hq₀'⟩ := isMeromorphicInCoordinatesOn_iInter_fin hq'
  refine ⟨hw,hz,(V).add_mem hv hv',m + m',Fin.append ψ ψ',Fin.append q q',
    (⋂ _ : Fin m, D) ∩ (⋂ _ : Fin m', D'),?_,?_,?_,⟨max R (max T T'),?_⟩,?_⟩
  · intro j
    cases j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hψ j
    | right j => rw [Fin.append_right]; exact hψ' j
  · exact fun _ h => ⟨Set.mem_iInter.mpr fun _ => hD h, Set.mem_iInter.mpr fun _ => hD' h⟩
  · intro j
    cases j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact (hq₀ j).mono' (ho.inter ho') Set.inter_subset_left
    | right j => rw [Fin.append_right]; exact (hq₀' j).mono' (ho.inter ho') Set.inter_subset_right
  · intro x hx
    rw [hR x (fun α hα => (le_max_left _ _).trans_lt (hx α hα)),
      hT x (fun α hα => ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hx α hα)),
      hT' x (fun α hα => ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hx α hα)),
      Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  · rw [he,he',Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]

variable (F a d hd) [CompactSpace (AdeleQuotient F)]

/-- The zero-parameter interchange has no nonzero fixed section on a
split-trivial datum whose blocks all represent the same cuspidal class. -/
def HasNoFixedSection (i j : Fin b) : Prop :=
  ∀ (T : ∀ k, CuspidalOperatorRealization F (d k)), (∀ k, IsTrivialOnSplitCentre (T k)) →
    HasCommonDatumClass F T → ∀ v : Ad → ℂ,
    IsCuspidalDatumSection d hd T (v ∘ (adelicHomeomorph F N).symm) →
    HasSlotExpansion F a d hd (Equiv.swap i j) v 0 v → v = 0

variable {F a d hd} {i j : Fin b}

private theorem section_of_classes {d' : Fin b → ℕ} {hd' : ∑ k, (d' k + 1) = a + 1}
    {T : ∀ k, CuspidalOperatorRealization F (d k)}
    {T' : ∀ k, CuspidalOperatorRealization F (d' k)}
    {φ : AdelicGL F N → ℂ}
    (hc : ∀ k, (⟨d' k, (T' k).isoClass⟩ : PositiveRankCuspidalClass F) =
      ⟨d k, (T k).isoClass⟩)
    (hφ : IsCuspidalDatumSection d' hd' T' φ) : IsCuspidalDatumSection d hd T φ := by
  have he : d' = d := funext fun k => congrArg (fun z : PositiveRankCuspidalClass F => z.1) (hc k)
  subst d'
  have heq : T' = T := by
    funext k
    have h := cuspidalOperatorMultiplicityOne F (d k) (T' k) (T k)
      ((PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff _ _).mp (hc k))
    have hex {U₁ U₂ : CuspidalOperatorRealization F (d k)} (h : U₁.realization = U₂.realization) :
        U₁ = U₂ := by
      cases U₁; cases U₂; simp only at h; subst_vars; rfl
    exact hex h
  subst T'
  exact hφ

/-- The sum of a section and its image under the interchange is fixed. -/
theorem HasNoFixedSection.sign (h : HasNoFixedSection F a d hd i j) :
    HasOriginSign F a d hd i j := by
  intro T hT₀ hcommon v hv
  obtain ⟨C,hc,_⟩ := exists_datumGramContour_coroot F a d hd hT₀ hv
  let hsm := (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  let hcalc := adelicDifferentialCommutator_of_smooth F G hsm
  have hev : (v ∘ (adelicHomeomorph F N).symm) ∘ adelicHomeomorph F N = v :=
    funext fun x => congrArg v ((adelicHomeomorph F N).symm_apply_apply x)
  have hmem : v ∈ datumSquareForms F a d hd := by
    have hv' := hv.isSquareIntegrableInducedForm_family (Nat.succ_pos a) hT₀ hsm hcalc
    rw [hev] at hv'
    exact hv'
  have hw : Equiv.swap i j ∈ C.weylSlots hc := (C.mem_weylSlots_iff hc _).mpr fun k =>
    congrArg (fun z : PositiveRankCuspidalClass F => z.1) (hcommon (Equiv.swap i j k) k)
  obtain ⟨u,hu⟩ := C.exists_slotImage hc hw hmem (z := 0) (by simp)
  have hex := (C.isSlotImage_iff hc).mp hu
  have hsec : IsCuspidalDatumSection d hd T (u ∘ (adelicHomeomorph F N).symm) := by
    have hex' := hex
    rw [← hev] at hex'
    exact section_of_classes (fun k => hcommon ((Equiv.swap i j).symm k) k)
      (hex'.permutedSection hT₀ hv)
  have hsum : IsCuspidalDatumSection d hd T ((v + u) ∘ (adelicHomeomorph F N).symm) :=
    isCuspidalDatumSection_of_mem_datumCoefficientSpace
      ((datumCoefficientSpace d hd T).add_mem ⟨hmem.1,hv.2.2.2.2⟩ ⟨hu.2.mem.1,hsec.2.2.2.2⟩)
  have hi : C.IsSlotImage hc (Equiv.swap i j) u 0 v := hu.inv
  have hfix := hex.add ((C.isSlotImage_iff hc).mp hi)
  rw [add_comm u v] at hfix
  have hz := h T hT₀ hcommon _ hsum hfix
  have he : u = -v := eq_neg_of_add_eq_zero_right hz
  rwa [← he]

end Langlands.Global.GeneralLinearResidual
