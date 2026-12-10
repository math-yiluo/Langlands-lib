import Langlands.Shimura.Unitary.KottwitzSplitChartFieldSliceIntegral
import Langlands.BaseChange.CyclicProductAssociatedMeasureLift

/-! # Matching of slice orbital integrals on one factor of a split chart

Let `C` be continuous cyclic coordinates on the factor `R = K_w ⊗[ℚ_p] L` of a split chart, with
field factor `L'`, let `y ∈ GL_n(K_w)` be semisimple with commutant `O[y]`, and let
`z ∈ GL_n(R)` have semisimple cyclic norm of its ordered product `ẑ ∈ GL_n(L')`, with fixed
algebra `S[z]`. If a test function `φ` on `GL_n(R)` and a test function `f` on `GL_n(K_w)`
concord, then near the identity the orbital integrals of the descended test functions on `O[y]`
and `S[z]` agree at every pair of slice points `u_A ∈ O[y]ˣ`, `u_B ∈ S[z]ˣ` for which a matrix
`g` conjugates the cyclic norm of `u_B ẑ` to `u_A y` regular semisimple and carries the
centralizer measure at `u_B - 1` to the one at `u_A - 1`. -/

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

local instance subgroupBorelSpace₅ {G : Type*} [Group G] [TopologicalSpace G]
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
local notation "O[" y "]" => adjointFixedAlgebra (twistedAdjointAlgEquiv (1 : F ≃ₐ[F] F) y)

omit [Fact (Nat.Prime p)] in
/-- A matrix with separable characteristic polynomial is semisimple. -/
theorem isSemisimpleMatrix_of_isRegularSemisimple {k : Type*} [Field k] {m : ℕ}
    {γ : GeneralLinear m k} (h : JacquetLanglands.IsRegularSemisimple γ) :
    IsSemisimpleMatrix γ.val := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.squarefree
  change Polynomial.aeval (Matrix.toLinAlgEquiv' γ.val) _ = 0
  rw [Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]

/-- The fixed algebra on the field factor is a topological ring. -/
local instance fieldFixedAlgebra_isTopologicalRing (z : H) : IsTopologicalRing (S[z]) :=
  inferInstanceAs (IsTopologicalRing (S[z]).toSubring)

/-- The commutant of a matrix over `K_w` is a topological ring. -/
local instance commutant_isTopologicalRing (y : GeneralLinear n F) : IsTopologicalRing (O[y]) :=
  inferInstanceAs (IsTopologicalRing (O[y]).toSubring)

/-- Inclusion of the units of the commutant of `y` into `GL_n(K_w)`. -/
abbrev commutantUnitEmbedding (y : GeneralLinear n F) : (O[y])ˣ →* GeneralLinear n F :=
  Units.map (O[y]).val.toMonoidHom

local notation "I[" y "]" => commutantUnitEmbedding (n := n) (q := q) y

variable (z : GeneralLinear n (q.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))
variable [MeasurableSpace (GeneralLinear n (q.1.adicCompletion K ⊗[BaseField p]
    D.extension.field.Carrier))]
  [BorelSpace (GeneralLinear n (q.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier))]
  [MeasurableSpace (fieldFixedAlgebra C z)ˣ] [BorelSpace (fieldFixedAlgebra C z)ˣ]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Matching of slice orbital integrals.** Let `y` be semisimple, let the ordered product of
`z` have semisimple cyclic norm, and let `φ` on `GL_n(R)` and `f` on `GL_n(K_w)` concord for the
measures `μH` and `μG`. There are open neighborhoods `V_A`, `V_B` of `0` in the commutant `O[y]`
and in the fixed algebra `S[z]`, and test functions `b_A`, `b_B` on them, such that for all
units `u_A`, `u_B` with `u_A - 1 ∈ V_A` and `u_B - 1 ∈ V_B` and every `g ∈ GL_n(L')` conjugating
the cyclic norm of `u_B ẑ` to the regular semisimple `u_A y`: whenever right Haar measures on
the centralizers of `u_A - 1` and `u_B - 1` correspond under `c ↦ g⁻¹ c g` and scalar extension,
and the quotient measures are compatible with `μA`, `μB` and give convergent orbital integrals,
the orbital integral of `b_A` at `u_A - 1` equals that of `b_B` at `u_B - 1`. The functions
`b_A`, `b_B` are slice descents of `f` and `φ` on `V_A`, `V_B`
(`HasOrdinarySliceIntegralDescent`, `HasFieldSliceIntegralDescent`). -/
theorem exists_sliceOrbitalMatching (y : GeneralLinear n F)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (O[y])ˣ] [BorelSpace (O[y])ˣ]
    (hy : Module.End.IsSemisimple y.val.toLin')
    (hN : HasSemisimpleCyclicNorm C.frobenius C.degree (C.orderedProduct z))
    (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure] [μG.IsInvInvariant]
    [μG.IsMulRightInvariant] [μG.Regular]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] [μH.Regular]
    (f : SchwartzBruhat (GeneralLinear n F)) (φ : SchwartzBruhat H)
    (hconc : AreConcordant (factorFrobeniusOver D q) (localDegree p θ nfun * j) μG μH ⇑φ ⇑f)
    (μA : Measure (O[y])ˣ) [μA.IsHaarMeasure] (μB : Measure (S[z])ˣ) [μB.IsHaarMeasure] :
    letI : MeasurableSpace G := borel G
    ∃ VA : Set (O[y]), IsOpen VA ∧ 0 ∈ VA ∧ (∀ X ∈ VA, IsUnit (1 + X)) ∧
    ∃ VB : Set (S[z]), IsOpen VB ∧ 0 ∈ VB ∧ (∀ X ∈ VB, IsUnit (1 + X)) ∧
    ∃ (bA : SchwartzBruhat (O[y])) (bB : SchwartzBruhat (S[z])),
      HasOrdinarySliceIntegralDescent y μG μA f VA bA ∧
      C.HasFieldSliceIntegralDescent z μH μB φ VB bB ∧
      ∀ (uA : (O[y])ˣ) (uB : (S[z])ˣ), uA.val - 1 ∈ VA → uB.val - 1 ∈ VB →
      ∀ g : G, g⁻¹ * cyclicNorm C.frobenius C.degree (J[z] uB * C.orderedProduct z) * g =
          baseChange F L n (I[y] uA * y) →
        JacquetLanglands.IsRegularSemisimple (I[y] uA * y) →
        ∀ (μCA : Measure (conjugationCentralizer (uA.val - 1))) [μCA.IsHaarMeasure]
          [μCA.IsMulRightInvariant]
          (μCB : Measure (conjugationCentralizer (uB.val - 1))) [μCB.IsHaarMeasure]
          [μCB.IsMulRightInvariant]
          (νA : Measure (LeftQuotient (conjugationCentralizer (uA.val - 1))))
          (νB : Measure (LeftQuotient (conjugationCentralizer (uB.val - 1)))),
          IsCompatible _ μA μCA νA → IsCompatible _ μB μCB νB →
          μCB.map (fun t => g⁻¹ * J[z] t.val * g) =
            μCA.map (fun t => baseChange F L n (I[y] t.val)) →
          OrbitalIntegralConverges (uA.val - 1) νA → OrbitalIntegralConverges (uB.val - 1) νB →
          ∫ t, orbitalIntegrand (uA.val - 1) bA t ∂νA =
            ∫ t, orbitalIntegrand (uB.val - 1) bB t ∂νB := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField _
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
  let := LocalFieldTopology.secondCountableTopology F
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : IsModuleTopology F L := PadicField.padicTowerModuleTopology p _ _
  let : Module.Finite F L := C.isCyclicAlgebra.1
  let : T2Space L := (finiteAlgebraTopology F L).1
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨VA, hVA, hVA0, hVAu, bA, hA⟩ := exists_ordinarySliceIntegralDescent y hy μG μA f
  obtain ⟨VB, hVB, hVB0, hVBu, bB, hB⟩ := C.exists_fieldSliceIntegralDescent z hN μH μB φ
  refine ⟨VA, hVA, hVA0, hVAu, VB, hVB, hVB0, hVBu, bA, bB, hA, hB, ?_⟩
  intro uA uB huA huB g hg hreg μCA _ _ μCB _ _ νA νB hcA hcB hmeas hconvA hconvB
  let γ := I[y] uA * y
  let z' := C.fieldSliceLift z uB
  have hss : IsSemisimpleMatrix γ.val := isSemisimpleMatrix_of_isRegularSemisimple hreg
  have hg' : g⁻¹ * cyclicNorm C.frobenius C.degree (C.orderedProduct z') * g =
      baseChange F L n γ := by
    rw [C.orderedProduct_fieldSliceLift]
    exact hg
  have hnorm : IsNormAssociated (factorFrobeniusOver D q) (localDegree p θ nfun * j) z' γ :=
    (C.isNormAssociated_orderedProduct_iff z' γ).mp ⟨g, hg'⟩
  have hNu : HasSemisimpleCyclicNorm C.frobenius C.degree (J[z] uB * C.orderedProduct z) := by
    rw [← C.orderedProduct_fieldSliceLift]
    exact C.hasSemisimpleCyclicNorm_of_isNormAssociated hnorm hss
  obtain ⟨μγ, _, _, _, hμγ, ⟨νG, hνG⟩, hA'⟩ := hA uA huA μCA νA hcA hconvA
  obtain ⟨μJ, _, _, _, hμJ, ⟨νJ, hνJ⟩, hB'⟩ := hB uB huB hNu μCB νB hcB hconvB
  rw [← hA' νG hνG, ← hB' νJ hνJ]
  -- the centralizer measures are associated
  have hσ : factorFrobeniusOver D q ^ ((C.tailLength + 1) * C.degree) = 1 := by
    rw [C.degree_eq]
    exact factorFrobeniusOver_pow_eq_one D q
  let κ := cyclicProductGLCoordinates (n := n) C.algebraEquiv C.continuous_toFun
    C.continuous_invFun
  let a : sigmaCentralizer (factorFrobeniusOver D q) n z' ≃ₜ*
      sigmaCentralizer C.frobenius n (List.ofFn (κ z')).prod :=
    C.fieldCentralizerEquiv z'
  have hμJ' : μJ.map (fun x => (a x).val) = μCB.map (fun t => J[z] t.val) := hμJ
  have hfirst : Continuous (fun x : sigmaCentralizer (factorFrobeniusOver D q) n z' =>
      (a x).val) := continuous_subtype_val.comp (map_continuous a)
  have hJ : Continuous (fun t : conjugationCentralizer (uB.val - 1) => J[z] t.val) :=
    (continuous_subtype_val.units_map _).comp continuous_subtype_val
  have hjA : Continuous (fun t : conjugationCentralizer (uA.val - 1) =>
      Units.map (O[y]).val.toMonoidHom t.val) :=
    (continuous_subtype_val.units_map _).comp continuous_subtype_val
  have hbc : Continuous (baseChange F L n) :=
    (C.isCyclicAlgebra.isClosedEmbedding_baseChange n).continuous
  have hconj : Continuous (fun h : G => g⁻¹ * h * g) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hg'' : g⁻¹ * cyclicNorm C.frobenius C.degree (List.ofFn (κ z')).prod * g =
      baseChange F L n γ := hg'
  have hZ : Measure.map Subtype.val (μJ.map a) =
      Measure.map (fun x : sigmaCentralizer (factorFrobeniusOver D q) n z' => κ x.val 0) μJ := by
    rw [Measure.map_map continuous_subtype_val.measurable (map_continuous a).measurable]
    rfl
  have hμ : Measure.map (fun x : sigmaCentralizer C.frobenius n (List.ofFn (κ z')).prod =>
        g⁻¹ * (x : G) * g) (μJ.map a) =
      Measure.map (fun t : glCentralizer γ => baseChange F L n t.val) μγ := by
    have hconj' : Continuous (fun x : sigmaCentralizer C.frobenius n (List.ofFn (κ z')).prod =>
        g⁻¹ * (x : G) * g) := hconj.comp continuous_subtype_val
    rw [Measure.map_map hconj'.measurable (map_continuous a).measurable]
    rw [show ((fun x : sigmaCentralizer C.frobenius n (List.ofFn (κ z')).prod =>
        g⁻¹ * (x : G) * g) ∘ a) = (fun h : G => g⁻¹ * h * g) ∘ (fun x => (a x).val) from rfl,
      ← Measure.map_map hconj.measurable hfirst.measurable, hμJ',
      Measure.map_map hconj.measurable hJ.measurable]
    change Measure.map (fun t : conjugationCentralizer (uB.val - 1) =>
      g⁻¹ * J[z] t.val * g) μCB = _
    rw [hmeas, show (fun t : glCentralizer γ => baseChange F L n t.val) =
        baseChange F L n ∘ Subtype.val from rfl,
      ← Measure.map_map hbc.measurable continuous_subtype_val.measurable, hμγ,
      Measure.map_map hbc.measurable hjA.measurable]
    rfl
  have hassoc : IsAssociatedMeasure (factorFrobeniusOver D q)
      ((C.tailLength + 1) * C.degree) z' γ μJ μγ :=
    IsAssociatedMeasure.of_cyclicProduct C.algebraEquiv C.continuous_toFun
      C.continuous_invFun C.shift C.wrap C.degree hσ hZ g hg''
      (hbc.comp continuous_subtype_val).measurable hμ
  have hassoc' : IsAssociatedMeasure (factorFrobeniusOver D q) (localDegree p θ nfun * j)
      z' γ μJ μγ := by
    obtain ⟨x, hx, hxμ⟩ := hassoc
    have hl : cyclicNorm (factorFrobeniusOver D q) ((C.tailLength + 1) * C.degree) z' =
        cyclicNorm (factorFrobeniusOver D q) (localDegree p θ nfun * j) z' :=
      congrArg (fun l => cyclicNorm (factorFrobeniusOver D q) l z') C.degree_eq
    refine ⟨x, ?_, hxμ⟩
    rw [← hl]
    exact hx
  exact (hconc.2 z' γ hnorm hreg μJ μγ νJ νG hνJ hνG hassoc').symm

end SplitChartCyclicFactor

end Langlands.Shimura.KottwitzLocal
