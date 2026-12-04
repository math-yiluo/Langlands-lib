import Langlands.Global.Arithmetic.HenniartGlobalizationExactStabilizerSpacedStatement
import Langlands.Global.Arithmetic.HenniartCommonBaseRealizationEvenProof
import Langlands.Global.Arithmetic.HenniartRegularHeckeInductionDatum
import Langlands.Global.Arithmetic.HenniartPrescribedBrauerSpan
import Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerSpacedProof
import Langlands.Correspondence.HenniartCyclicComparisonAssemblyTC

/-! # Spaced Harris data in Henniart's relative globalization -/

noncomputable section

set_option autoImplicit false

universe uK uQ uW uP

namespace Langlands.Global

open NumberField Weil.Local CompletionPadic LocalFactor.CommonClosure
open ClassFieldTheory.Global ClassFieldTheory.Global.RelativeWeilGroup
open VirtualRepresentation VirtualRepresentation.RelativeGlobal Automorphic
open GeneralPosition

/-- A single CM base of even real degree supports the spaced inducing characters for
all the Brauer generators needed for a finite Galois quotient. -/
theorem henniartGlobalizationExactStabilizerSpacedTC_of_inputs :
    HenniartGlobalizationExactStabilizerSpacedTCReductionStatement.{uK, uQ, uW, uP} := by
  intro hRealize hccre hlir hacc hasi _ hHarris c hc p _ K Q _ _ q
  have : CharZero K.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) K.Carrier).injective
  have : IsGalois K.Carrier (AlgebraicClosure K.Carrier) := ⟨⟩
  obtain ⟨U, hNormal, hOpen, hKernel⟩ := exists_open_normal_le K (factoringKernelClosure K q)
    (factoringKernelClosure_isOpen K q)
  let Uc : ClosedSubgroup (Field.absoluteGaloisGroup K.Carrier) :=
    ⟨U, U.isClosed_of_isOpen hOpen⟩
  have hFix : (IntermediateField.fixedField U).fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField Uc
  have : FiniteDimensional K.Carrier (IntermediateField.fixedField U) :=
    (InfiniteGalois.isOpen_iff_finite _).mp (by rwa [hFix])
  let M : Extension K := ⟨IntermediateField.fixedField U, inferInstance⟩
  have : IsGalois K.Carrier M.field := IsGalois.of_fixedField_normal_subgroup U (hn := hNormal)
  have hM : weilSubgroup K M ≤ factoringKernelClosure K q := by
    intro w hw
    change localProjection K w ∈ (IntermediateField.fixedField U).fixingSubgroup at hw
    exact hKernel w (hFix ▸ hw)
  obtain ⟨F, _, _, _, v, ι, hι, hιs, hEven, hConfs⟩ := henniartCommonBaseRealizationEven p K M
  choose D Lg iD iLg nD nLg cD cLg aD aLg aDLg K₀ P Ps φ φs θ hConf hPlace hIso
    using hConfs
  have hp : residuePrime v = p := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hPlaces, -⟩ := hConf M le_rfl
    have hmem := (hPlaces (P M le_rfl).v (List.mem_cons_self ..)).1
    rw [hPlace M le_rfl] at hmem
    exact residuePrime_eq_of_natCast_mem v hmem
  subst hp
  let f := completionAlgEquivOfContinuous v K rfl ι hιs
  have : Finite {B : Extension K // B.field ≤ M.field} := finite_extension_le K M
  let E := familyGaloisOverfield F (fun i : {B : Extension K // B.field ≤ M.field} => D i.1 i.2)
  refine ⟨F, E.carrier, inferInstance, inferInstance, IsCMField.isTotallyComplex F, inferInstance,
    inferInstance, inferInstance, inferInstance, v, rfl, f, ?_⟩
  intro _ x hx
  let T := completionWeilTransportEquiv v rfl K f
  let R := (ExactGrothendieckGroup.continuousRestrict (completionWeilTransport v rfl K f)).comp
    ((LocalWeil.realizeExact (padicField v)).comp (LocalWeil.includeUnitary (padicField v)))
  let V := (weilImage.{0, uW, uP} F E.carrier c v).map R
  change LocalWeil.realizeExact K (LocalWeil.includeUnitary K x) ∈ V
  refine realizeExact_includeUnitary_mem_of_induced.{uK, 0, uW, uQ} K q M hM rfl
    (padicField v) T V ?_ x hx
  intro B hB A hA η hη
  let := E.algebraMember ⟨B, hB⟩
  have := E.tower ⟨B, hB⟩
  obtain ⟨-, -, -, u, _, _, ξ, r, π, eu, z, -, -, hreg, hconj, hπ, heu, hz, heq⟩ :=
    exists_regularHeckeInduction_datum_at.{uK, uW, uP} hHarris hRealize hccre K v ι hι hιs rfl
      B (K₀ B hB) (P B hB) (Ps B hB) (φ B hB) (φs B hB) (θ B hB) (hConf B hB) hEven
      (hPlace B hB) (hIso B hB) A hA η hη
  obtain ⟨y, hy, hExact⟩ := Henniart.Numerical.exists_weilImage_realizeExact_monomialTC
    (L := E.carrier) hlir cuspidalAllLocalIrreduciblePresentationExistence hacc hasi hc
    v u ξ hreg hconj π hπ eu heu z hz
  exact ⟨y, hy, congrArg (ExactGrothendieckGroup.continuousRestrict (completionWeilTransport v rfl K f))
    (hExact.trans heq)⟩

/-- The unrestricted induction input applies over the common CM base as well. -/
theorem henniartGlobalizationExactStabilizerSpacedReduction :
    HenniartGlobalizationExactStabilizerSpacedReductionStatement.{uK, uQ, uW, uP} := by
  intro hccre hlir hacc hasi htransfer hHarris c hc p _ K Q _ _ q
  have hasiTC : AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP} := by
    intro c' hc' F E _ _ _ _ _ _ _ _ r S π
    exact hasi c' hc' F E S π
  obtain ⟨F, E, _, _, _, _, _, _, _, v, hp, f, hCov⟩ :=
    henniartGlobalizationExactStabilizerSpacedTC_of_inputs.{uK, uQ, uW, uP}
      harrisDatumCharacterRealizationExactStabilizerSpaced hccre hlir hacc hasiTC htransfer hHarris
      c hc p K q
  exact ⟨F, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, v, hp, f, hCov⟩

end Langlands.Global
