import Langlands.Correspondence.HenniartCandidateExistenceExactStabilizerSpacedTCReductionStatement
import Langlands.Correspondence.HenniartCandidateExistenceExactStabilizerTCReductionProof
import Langlands.Correspondence.HenniartCyclicComparisonAssemblyTC
import Langlands.ClassFieldTheory.Local.LocalRelativeClassFormationProof
import Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerSpacedProof
import Langlands.Global.Arithmetic.HenniartHarrisDatumSpacedProof
import Langlands.Global.Arithmetic.HenniartPrescribedBrauerSpan
import Langlands.Global.Arithmetic.HenniartRegularHeckeInductionDatum

/-!
# Candidate existence from the spaced exact-stabilizer inputs

The spaced CM field realization and corrected monomial inductions give the
relative globalization needed by the candidate-existence construction.
-/

set_option autoImplicit false

universe uK uW uP uE uQ

namespace Langlands.Henniart

open NumberField Global Global.CompletionPadic Global.PoleComparison
open ClassFieldTheory.Global ClassFieldTheory.Global.RelativeWeilGroup
open LocalFactor.CommonClosure VirtualRepresentation VirtualRepresentation.RelativeGlobal Weil.Local
open GeneralPosition

set_option maxHeartbeats 2000000 in
/-- The totally complex relative globalization from the spaced form of
Harris's Proposition 4.8 and the totally complex form of Henniart's Theorem 2.4. -/
private theorem relativeGaloisGlobalization_of_spaced
    (hHarris : Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP})
    (hInduction : AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP}) :
    RelativeGaloisGlobalizationTC.{uK, uQ, uW, uP} := by
  intro c hc p _ K Q _ _ q
  have : CharZero K.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) K.Carrier).injective
  have : IsGalois K.Carrier (AlgebraicClosure K.Carrier) := ⟨⟩
  obtain ⟨U, hUn, hUo, hUN⟩ := exists_open_normal_le K (factoringKernelClosure K q)
    (factoringKernelClosure_isOpen K q)
  let Uc : ClosedSubgroup (Field.absoluteGaloisGroup K.Carrier) :=
    ⟨U, U.isClosed_of_isOpen hUo⟩
  have hFix : (IntermediateField.fixedField U).fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField Uc
  have : FiniteDimensional K.Carrier (IntermediateField.fixedField U) :=
    (InfiniteGalois.isOpen_iff_finite _).mp (by rw [hFix]; exact hUo)
  let B : Extension K := ⟨IntermediateField.fixedField U, inferInstance⟩
  have : IsGalois K.Carrier B.field := IsGalois.of_fixedField_normal_subgroup U (hn := hUn)
  have hB : weilSubgroup K B ≤ factoringKernelClosure K q := by
    intro w hw
    change localProjection K w ∈ (IntermediateField.fixedField U).fixingSubgroup at hw
    exact hUN w (hFix ▸ hw)
  -- The base and its completion serve every intermediate field of `B`.
  obtain ⟨F, _, _, _, v, ι, hι, hιs, hFamily⟩ := henniartHarrisDatumSpaced p K B
  obtain ⟨e, he⟩ := LocalClassField.commonClosureReciprocityExistence p K K.canonicalTopologicalData
  choose D Lg iD iLg nD nLg cD cLg aD aLg aDLg K₀ P Ps φ φs θ χ χs ξ hConf hPlace hIso hDatum _
    using fun D hD => hFamily D hD e he (1 : FieldCharacter K D)
  have hEven : Harris.HasEvenRealDegree F := (hDatum B le_rfl).2.1
  have hpv : residuePrime v = p := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hPlaces, -⟩ := hConf B le_rfl
    have hmem := (hPlaces (P B le_rfl).v (List.mem_cons_self ..)).1
    rw [hPlace B le_rfl] at hmem
    exact residuePrime_eq_of_natCast_mem v hmem
  let f := completionAlgEquivOfContinuous v K hpv ι hιs
  let T := completionWeilTransportEquiv v hpv K f
  have : Finite {D : Extension K // D.field ≤ B.field} := finite_extension_le K B
  let L := familyGaloisOverfield F (fun i : {D : Extension K // D.field ≤ B.field} => D i.1 i.2)
  refine ⟨F, L.carrier, inferInstance, inferInstance, IsCMField.isTotallyComplex F,
    inferInstance, inferInstance, inferInstance, inferInstance, v, hpv, f, ?_⟩
  intro _ x hx
  let R := ExactGrothendieckGroup.continuousRestrict.{0, uK, uW}
    (T : localWeilGroup K →ₜ* localWeilGroup (padicField v))
  let X := (LocalWeil.realizeExact (padicField v)).comp (LocalWeil.includeUnitary (padicField v))
  let V := (weilImage.{0, uW, uP} F L.carrier c v).map (R.comp X)
  have hcover : LocalWeil.realizeExact K (LocalWeil.includeUnitary K x) ∈ V := by
    refine realizeExact_includeUnitary_mem_of_induced.{uK, 0, uW, uQ} K q B hB hpv
      (padicField v) T V ?_ x hx
    intro B' hB' A hA η hη
    let := L.algebraMember ⟨B', hB'⟩
    have := L.tower ⟨B', hB'⟩
    obtain ⟨-, -, -, u, _, _, ω, r, π, eu, z, -, -, hreg, hconj, hπ, heu, hz, heq⟩ :=
      exists_regularHeckeInduction_datum_at.{uK, uW, uP}
        hHarris harrisDatumCharacterRealizationExactStabilizerSpaced
        LocalClassField.commonClosureReciprocityExistence K v ι hι hιs hpv B'
        (K₀ B' hB') (P B' hB') (Ps B' hB') (φ B' hB') (φs B' hB') (θ B' hB')
        (hConf B' hB') hEven (hPlace B' hB') (hIso B' hB') A hA η hη
    obtain ⟨y, hy, hExact⟩ := Numerical.exists_weilImage_realizeExact_monomialTC
      (L := L.carrier) localInducedRestriction Automorphic.cuspidalAllLocalIrreduciblePresentationExistence
      associatedCentralCharacter hInduction hc v u ω hreg hconj π hπ eu heu z hz
    exact ⟨y, hy, congrArg R (hExact.trans heq)⟩
  obtain ⟨y, hy, hxy⟩ := hcover
  exact ⟨y, hy, hxy⟩

/-- Henniart's candidate existence with Harris's spaced exact-stabilizer hypothesis over
CM fields and the remaining induction and factor inputs over totally complex fields. -/
theorem candidateExistenceExactStabilizerSpacedTCReduction :
    CandidateExistenceExactStabilizerSpacedTCReductionStatement.{uK, uW, uP, uE, uQ} := by
  intro hHarris hInduction hPole hComposite
  exact candidateExistence_of_relativeGaloisGlobalizationTC
    (relativeGaloisGlobalization_of_spaced.{uK, uW, uP, uQ} hHarris hInduction)
    ClassFieldTheory.Local.localRelativeClassFormation hPole hComposite

end Langlands.Henniart
