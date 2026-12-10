import Langlands.BaseChange.TwistedCharacter.OrdinarySliceIntegralDescent
import Langlands.BaseChange.AuxiliaryMatchingCore
import Langlands.Shimura.Unitary.KottwitzSplitChartFieldOrbitalDescent
import Langlands.Shimura.Unitary.KottwitzSplitChartFactorMatching

/-! # Twisted orbital integrals on a split chart factor as orbital integrals on the fixed algebra

Let `C` be continuous cyclic coordinates on the factor `R = K_w ⊗[ℚ_p] L` of a split chart, with
field factor `L'`, and let `z ∈ GL_n(R)` have semisimple cyclic norm of its ordered product
`ẑ ∈ GL_n(L')`, with fixed algebra `S[z]`. Near `u = 1`, the twisted orbital integral of a test
function `f` on `GL_n(R)` at the slice point `z'` (the first coordinate of `z` multiplied by `u`)
is the orbital integral at `u - 1` of one test function `b` on `S[z]`. The twisted centralizer
measure at `z'` is obtained from the centralizer measure of `u - 1` through the slice
centralizer identification on `GL_n(L')` and the first coordinate. -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.Unramified
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.HarmonicAnalysis.UnitConjugation

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

local instance subgroupBorelSpace₄ {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero splitGeometricBaseAlgebra extensionAlgebraInst
  extensionScalarTowerInst factorAlgebra factorFieldAlgebra factorField_isScalarTower
  heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  factorTopology factor_isModuleTopology factor_isTopologicalRing

variable {D : TestDatum.{u, v, w, uU} c θ nfun j}
variable {q : FinitePlacesAbove K (rationalPrimePlace p)}
variable {e : q.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p}

namespace SplitChartCyclicFactor

variable (C : SplitChartCyclicFactor D q e)

local notation "F" => PadicField.Carrier (splitPlaceField q)
local notation "L" => PadicField.Carrier (factorField D q e)
local notation "R" =>
  HeightOneSpectrum.adicCompletion K (Subtype.val q) ⊗[BaseField p] D.extension.field.Carrier
local notation "G" => GeneralLinear n L
local notation "H" => GeneralLinear n R
local notation "S[" z "]" => fieldFixedAlgebra C z
local notation "J[" z "]" => fieldUnitEmbedding C z

variable (z : GeneralLinear n (q.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))
variable [MeasurableSpace (GeneralLinear n (q.1.adicCompletion K ⊗[BaseField p]
    D.extension.field.Carrier))]
  [BorelSpace (GeneralLinear n (q.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))]
  [MeasurableSpace (fieldFixedAlgebra C z)ˣ] [BorelSpace (fieldFixedAlgebra C z)ˣ]

/-- **Slice descent of twisted orbital integrals on the factor.** For an open set `V` of the
fixed algebra `S[z]` and a test function `b` on `S[z]`: for every unit `u` of `S[z]` with
`u - 1 ∈ V` at which the cyclic norm of `u ẑ` is semisimple, every right Haar measure `μT` on
the centralizer of `u - 1` and every quotient measure `νT` compatible with `μS` and `μT` for which
the orbital integrals at `u - 1` converge, there is a regular right Haar measure `μJ` on the
twisted centralizer of the slice point `z'` whose first-coordinate image is the image of `μT`;
quotient measures `νJ` compatible with `μH` and `μJ` exist, and for each of them the twisted
orbital integral of `f` at `z'` equals the orbital integral of `b` at `u - 1`. -/
def HasFieldSliceIntegralDescent (μH : Measure H) (μS : Measure (S[z])ˣ) (f : SchwartzBruhat H)
    (V : Set (S[z])) (b : SchwartzBruhat (S[z])) : Prop :=
  letI : MeasurableSpace G := borel G
  letI : IsTopologicalRing (S[z]) := inferInstanceAs (IsTopologicalRing (S[z]).toSubring)
  ∀ u : (S[z])ˣ, u.val - 1 ∈ V →
    HasSemisimpleCyclicNorm C.frobenius C.degree (J[z] u * C.orderedProduct z) →
    ∀ (μT : Measure (conjugationCentralizer (u.val - 1))) [μT.IsHaarMeasure]
      [μT.IsMulRightInvariant]
      (νT : Measure (LeftQuotient (conjugationCentralizer (u.val - 1)))),
      IsCompatible _ μS μT νT → OrbitalIntegralConverges (u.val - 1) νT →
      ∃ (μJ : Measure (sigmaCentralizer (factorFrobeniusOver D q) n (C.fieldSliceLift z u)))
        (_ : μJ.IsHaarMeasure) (_ : μJ.IsMulRightInvariant) (_ : μJ.Regular),
        μJ.map (fun x => ((C.fieldCentralizerEquiv (C.fieldSliceLift z u)) x).val) =
          μT.map (fun t => J[z] t.val) ∧
        (∃ νJ, IsCompatible _ μH μJ νJ) ∧
        ∀ νJ, IsCompatible _ μH μJ νJ →
          twistedOrbitalIntegral (entrywiseAut (factorFrobeniusOver D q) n)
              (C.fieldSliceLift z u) νJ f =
            ∫ t, orbitalIntegrand (u.val - 1) b t ∂νT

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Twisted orbital integrals on the factor as orbital integrals on the fixed algebra.** If
the ordered product of `z` has semisimple cyclic norm, then for a regular right Haar measure `μH`
on `GL_n(R)` and a Haar measure `μS` on `S[z]ˣ` there are an open neighborhood `V` of `0` in the
fixed algebra `S[z]`, on which `1 + X` is a unit, and a test function `b` on `S[z]` for which
`HasFieldSliceIntegralDescent` holds. -/
theorem exists_fieldSliceIntegralDescent
    (hN : HasSemisimpleCyclicNorm C.frobenius C.degree (C.orderedProduct z))
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] [μH.Regular]
    (μS : Measure (S[z])ˣ) [μS.IsHaarMeasure] (f : SchwartzBruhat H) :
    ∃ V : Set (S[z]), IsOpen V ∧ 0 ∈ V ∧ (∀ X ∈ V, IsUnit (1 + X)) ∧
      ∃ b : SchwartzBruhat (S[z]), C.HasFieldSliceIntegralDescent z μH μS f V b := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField _
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
  let := LocalFieldTopology.secondCountableTopology F
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : IsModuleTopology F L := PadicField.padicTowerModuleTopology p _ _
  let : Module.Finite F L := C.isCyclicAlgebra.1
  let : T2Space L := (finiteAlgebraTopology F L).1
  let : LocallyCompactSpace G :=
    (generalLinear_isLocallyProfinite_of_finiteAlgebra («F» := F) (E := L) n).locallyCompactSpace
  let : SecondCountableTopology G :=
    generalLinear_secondCountable_of_finiteAlgebra («F» := F) (E := L) n
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : IsTopologicalRing (S[z]) := inferInstanceAs (IsTopologicalRing (S[z]).toSubring)
  have hδ := isSemisimple_twistedAdjoint_of_cyclicNorm C.isCyclicAlgebra (C.orderedProduct z) hN
  obtain ⟨V₁, hV₁, hV₁0, hVu, W, hW, hWz, b, hb⟩ := C.exists_fieldOrbitalDescent z hN μH μS f
  obtain ⟨V₂, hV₂, hV₂0, hV₂eq⟩ :=
    exists_twistedSliceCentralizer C.frobenius (C.orderedProduct z) hδ
  have hj := isClosedEmbedding_fixedUnits C.frobenius (C.orderedProduct z)
  have hcont : Continuous fun u : (S[z])ˣ =>
      normCoefficients C.isCyclicAlgebra (J[z] u * C.orderedProduct z) :=
    (continuous_normCoefficients C.isCyclicAlgebra).comp (hj.continuous.mul continuous_const)
  let : IsModuleTopology F (Matrix (Fin n) (Fin n) L) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → L))
  let : IsModuleTopology F (S[z]) :=
    UnitConjugation.isModuleTopology_submodule (Subalgebra.toSubmodule (S[z]))
  let : Module.Finite F (S[z]) :=
    FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (S[z]))
  have hunits : IsOpenEmbedding (Units.val : (S[z])ˣ → S[z]) :=
    finiteAlgebra_isOpenEmbedding_unitsVal («F» := F)
  have h1 : (1 : (S[z])ˣ) ∈ (fun u : (S[z])ˣ =>
      normCoefficients C.isCyclicAlgebra (J[z] u * C.orderedProduct z)) ⁻¹' W := by
    show normCoefficients C.isCyclicAlgebra (J[z] 1 * C.orderedProduct z) ∈ W
    rw [map_one, one_mul]
    exact hWz
  obtain ⟨V₃, hV₃, hV₃0, hV₃W⟩ :=
    exists_nhds_zero_of_isOpen_units hunits (hW.isOpen.preimage hcont) h1
  refine ⟨V₁ ∩ V₂ ∩ V₃, (hV₁.inter hV₂).inter hV₃, ⟨⟨hV₁0, hV₂0⟩, hV₃0⟩,
    fun X hX => hVu X hX.1.1, b, ?_⟩
  unfold HasFieldSliceIntegralDescent
  intro u hu hNu μT _ _ νT hT hconv
  let z' := C.fieldSliceLift z u
  have hy : C.orderedProduct z' = J[z] u * C.orderedProduct z := C.orderedProduct_fieldSliceLift z u
  have hWu : normCoefficients C.isCyclicAlgebra (C.orderedProduct z') ∈ W := by
    rw [hy]
    exact hV₃W u hu.2
  have hNz' : HasSemisimpleCyclicNorm C.frobenius C.degree (C.orderedProduct z') := by
    rw [hy]
    exact hNu
  have hZ : sigmaCentralizer C.frobenius n (C.orderedProduct z') =
      (conjugationCentralizer (u.val - 1)).map J[z] := by
    rw [hy]
    exact hV₂eq u hu.1.2
  let Ψ : conjugationCentralizer (u.val - 1) ≃ₜ*
      sigmaCentralizer C.frobenius n (C.orderedProduct z') :=
    (subgroupMapContinuousMulEquiv J[z] hj.isEmbedding _).trans
      (subgroupContinuousMulEquivOfEq hZ.symm)
  let a := C.fieldCentralizerEquiv z'
  let μZ := μT.map Ψ
  have hμZ : μZ.IsHaarMeasure := Ψ.isHaarMeasure_map μT
  have hμZ' : μZ.IsMulRightInvariant := isMulRightInvariant_map Ψ μT
  have hclosedZ : IsClosed ((sigmaCentralizer C.frobenius n (C.orderedProduct z') : Subgroup G) :
      Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul
      (continuous_entrywiseAut C.frobenius n)) continuous_const
  let : LocallyCompactSpace (sigmaCentralizer C.frobenius n (C.orderedProduct z')) :=
    hclosedZ.locallyCompactSpace
  let : TopologicalSpace.PseudoMetrizableSpace G := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace
      (sigmaCentralizer C.frobenius n (C.orderedProduct z')) :=
    hclosedZ.isClosedEmbedding_subtypeVal.isEmbedding.isInducing.pseudoMetrizableSpace
  have hμZr : μZ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μZ
  let μJ := μZ.map a.symm
  have hμJ : μJ.IsHaarMeasure := a.symm.isHaarMeasure_map μZ
  have hμJ' : μJ.IsMulRightInvariant := isMulRightInvariant_map a.symm μZ
  have hμJr : μJ.Regular := hμZr.map a.symm.toHomeomorph
  have hmap : μJ.map (fun x => (a x).val) = μT.map (fun t => J[z] t.val) := by
    have ha : Measurable (fun x : sigmaCentralizer (factorFrobeniusOver D q) n z' => (a x).val) :=
      (continuous_subtype_val.comp a.continuous).measurable
    have hc : Continuous ((fun x => (a x).val) ∘ a.symm) :=
      (continuous_subtype_val.comp a.continuous).comp (map_continuous a.symm)
    change (μZ.map a.symm).map _ = _
    rw [Measure.map_map ha (map_continuous a.symm).measurable]
    change (μT.map Ψ).map _ = _
    rw [Measure.map_map hc.measurable (map_continuous Ψ).measurable]
    congr 1
    funext t
    simp only [Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]
    rfl
  have := (factorGeneralLinear_locallyCompact_t2 D q n).1
  have := (factorGeneralLinear_locallyCompact_t2 D q n).2
  have hclosedJ : IsClosed ((sigmaCentralizer (factorFrobeniusOver D q) n z' : Subgroup H) :
      Set H) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul
      (ResidueRigidity.continuous_entrywiseAut_moduleTopology (factorFrobeniusOver D q) n))
      continuous_const
  refine ⟨μJ, hμJ, hμJ', hμJr, hmap, compatibleMeasureExists _ hclosedJ μH μJ, ?_⟩
  intro νJ hJ
  exact hb u hu.1.1 hWu hNz' μJ μT νJ νT hJ hT hmap hconv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
omit [Module.Finite ℚ A] in
/-- **The field slice descent at the identity.** Let the ordered product of `z` have semisimple
cyclic norm. If `HasFieldSliceIntegralDescent` holds on a neighborhood `V` of `0` with test
function `b`, for a right Haar measure `μS` on `S[z]ˣ`, then for the twisted centralizer measure
`μJ` of `z` whose first-coordinate image is the image of `μS`, and every quotient measure
compatible with `μH` and `μJ`, the twisted orbital integral of `f` at `z` is `b(0)`. -/
theorem HasFieldSliceIntegralDescent.twistedOrbitalIntegral_eq
    (hN : HasSemisimpleCyclicNorm C.frobenius C.degree (C.orderedProduct z))
    {μH : Measure H} {μS : Measure (S[z])ˣ} {f : SchwartzBruhat H} {V : Set (S[z])}
    {b : SchwartzBruhat (S[z])} (hD : C.HasFieldSliceIntegralDescent z μH μS f V b)
    (hV : (0 : S[z]) ∈ V) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
    (μJ : Measure (sigmaCentralizer (factorFrobeniusOver D q) n z)) [μJ.IsMulRightInvariant]
    (νJ : Measure (LeftQuotient (sigmaCentralizer (factorFrobeniusOver D q) n z)))
    (hνJ : IsCompatible _ μH μJ νJ) :
    letI : MeasurableSpace G := borel G
    μJ.map (fun x => ((C.fieldCentralizerEquiv z) x).val) = μS.map J[z] →
      twistedOrbitalIntegral (entrywiseAut (factorFrobeniusOver D q) n) z νJ f = b 0 := by
  intro hμJ
  let : MeasurableSpace G := borel G
  let : NontriviallyNormedField F := LocalGalois.localNormedField _
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
  let := LocalFieldTopology.secondCountableTopology F
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : IsModuleTopology F L := PadicField.padicTowerModuleTopology p _ _
  let : Module.Finite F L := C.isCyclicAlgebra.1
  let : T2Space L := (finiteAlgebraTopology F L).1
  let : BorelSpace G := ⟨rfl⟩
  let : IsTopologicalRing (S[z]) := inferInstanceAs (IsTopologicalRing (S[z]).toSubring)
  have hj := isClosedEmbedding_fixedUnits C.frobenius (C.orderedProduct z)
  have hT : ∀ g, g ∈ conjugationCentralizer ((1 : (S[z])ˣ).val - 1) := by
    intro g
    rw [Units.val_one, sub_self, conjugationCentralizer_zero]
    exact Subgroup.mem_top g
  let e := continuousMulEquivOfForallMem _ hT
  let μT := μS.map e
  have : μT.IsHaarMeasure := e.isHaarMeasure_map μS
  have : μT.IsMulRightInvariant := isMulRightInvariant_map e μS
  have hμT : μT.map Subtype.val = μS := by
    rw [Measure.map_map continuous_subtype_val.measurable (map_continuous e).measurable]
    exact Measure.map_id
  have := subsingleton_leftQuotient_of_forall_mem hT
  have hconv : OrbitalIntegralConverges ((1 : (S[z])ˣ).val - 1)
      (Measure.dirac (Quotient.mk _ 1)) := fun φ => by
    rw [show orbitalIntegrand ((1 : (S[z])ˣ).val - 1) φ =
        fun _ => orbitalIntegrand ((1 : (S[z])ˣ).val - 1) φ (Quotient.mk _ 1) from
      funext fun q => congrArg _ (Subsingleton.elim q _)]
    exact integrable_const _
  have hN1 : HasSemisimpleCyclicNorm C.frobenius C.degree (J[z] 1 * C.orderedProduct z) := by
    rw [map_one, one_mul]
    exact hN
  obtain ⟨μJ', _, _, _, hmap, -, hint⟩ := hD 1 (by simpa using hV) hN1 μT _
    (isCompatible_dirac_of_forall_mem _ hT μS μT hμT) hconv
  have hclosed : IsClosed ((sigmaCentralizer C.frobenius n (C.orderedProduct z) : Subgroup G) :
      Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul
      (continuous_entrywiseAut C.frobenius n)) continuous_const
  have hι : MeasurableEmbedding
      (fun x : sigmaCentralizer (factorFrobeniusOver D q) n z =>
        ((C.fieldCentralizerEquiv z) x).val) :=
    (MeasurableEmbedding.subtype_coe hclosed.measurableSet).comp
      (C.fieldCentralizerEquiv z).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  refine twistedOrbitalIntegral_eq_of_map_eq (entrywiseAut (factorFrobeniusOver D q) n)
    (fun δ x => ((C.fieldCentralizerEquiv δ) x).val) (μH' := μJ') (C.fieldSliceLift_one z) hι
    ?_ (fun ν hν => ?_) νJ hνJ
  · rw [hmap, hμJ]
    change (μS.map e).map _ = _
    rw [Measure.map_map (show Measurable fun t : conjugationCentralizer
        ((1 : (S[z])ˣ).val - 1) => J[z] t.val from
          (hj.continuous.comp continuous_subtype_val).measurable)
      (map_continuous e).measurable]
    rfl
  · refine (hint ν hν).trans ?_
    rw [show orbitalIntegrand ((1 : (S[z])ˣ).val - 1) ⇑b =
        fun _ => orbitalIntegrand ((1 : (S[z])ˣ).val - 1) ⇑b (Quotient.mk _ 1) from
      funext fun q => congrArg _ (Subsingleton.elim q _), integral_const, orbitalIntegrand_mk]
    simp

end SplitChartCyclicFactor

end Langlands.Shimura.KottwitzLocal
