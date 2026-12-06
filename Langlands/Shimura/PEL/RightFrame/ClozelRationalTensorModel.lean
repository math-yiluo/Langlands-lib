import Langlands.Shimura.PEL.HarrisTaylorCMActualDegreeConcentrationProof
import Langlands.Shimura.PEL.HarrisTaylorCMClozelRationalCoefficientStatement
import Langlands.Shimura.PEL.RightFrame.ClozelNormalizedCoefficientCohomology
import Langlands.Shimura.Unitary.ClosedIrreducibleArchimedeanConstituentStatement
import Langlands.Shimura.Unitary.SimilitudeCohomologicalRationalityStatement

/-! # A rational model of the cohomological similitude tensor factor -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry MeasureTheory _root_.Algebra
open scoped CategoryTheory.MonObj Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraInvolution Langlands.Archimedean Langlands.Global Langlands.GroupScheme
open RestrictionSplitCentre
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {hG : IsConnectedReductive D.rationalGroupScheme}
  {hU : IsConnectedReductive D.rationalUnitaryGroupScheme}
  {T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme
    centralSplitTorusCharacter hU)}

local notation "I" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "J" => harrisArchimedeanInvolution (r + 1) I d₀
local notation "U" => D.rationalUnitaryGroupScheme
local notation "P" => D.archimedeanPair C
local notation "P₀" => harrisUnitaryPair (r + 1) I d₀
local notation "K₀" => harrisUnitaryK (r + 1) I d₀
local notation "𝔲" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "incU" => D.unitaryArchimedeanPairInclusion C
local notation "H₀" => Lp ℂ 2 (canonicalMeasure ℚ U)
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints

set_option maxHeartbeats 850000 in
/-- The unitary summand has a cohomological archimedean constituent for
every Clozel coefficient system of the given weight. -/
def IsClozelCohomologicalUnitarySummand
    (hU : IsConnectedReductive U)
    (T₀ : Subrepresentation (canonicalL2RightAction ℚ U centralSplitTorusCharacter hU))
    (wt : ArchimedeanGL.EmbeddingIndex F → Fin (r + 1) → ℤ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
    (ξK : Representation ℂ (J).unitary W) (ξ : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ W),
    C.IsClozelCoefficient wt ξK ξ →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ K₀ V) (π : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ V) (b : V →ₗ[ℂ] H₀),
      (P₀).IsGKModule ρ π ∧ IsIrreducibleGKModule ρ π ∧
      D.IsUnitaryArchimedeanEmbedding C centralSplitTorusCharacter hU T₀ ρ π b ∧
      ∃ q : ℕ, Nontrivial (harrisUnitaryTensorCohomology ρ π ξK ξ q)

variable (Q : D.ClozelSimilitudeTensorRealization C hG hU T₀)

local notation "S" => Q.factors
local notation "St" => Q.factors.multiplierTwist Q.exponent

set_option maxHeartbeats 1800000 in
/-- A rational finite factor, its complex comparison with the selected
norm-twisted factor, and a regular coefficient giving middle cohomology. -/
structure ClozelRationalTensorModel where
  (fieldCarrier : Type)
  [fieldInstance : Field fieldCarrier]
  [numberFieldInstance : NumberField fieldCarrier]
  embedding : fieldCarrier →+* ℂ
  (finiteCarrier : Type)
  [finiteAddCommGroup : AddCommGroup finiteCarrier]
  [finiteModule : Module fieldCarrier finiteCarrier]
  finiteAction : Representation fieldCarrier Gf finiteCarrier
  finiteComparison :
    letI : Algebra fieldCarrier ℂ := embedding.toAlgebra
    (ℂ ⊗[fieldCarrier] finiteCarrier) ≃ₗ[ℂ] (St).finite
  intertwinesFinite :
    letI : Algebra fieldCarrier ℂ := embedding.toAlgebra
    ∀ g : Gf, finiteComparison.toLinearMap ∘ₗ (finiteAction g).baseChange ℂ =
      (St).finiteAction g ∘ₗ finiteComparison.toLinearMap
  (coefficientCarrier : Type)
  [coefficientAddCommGroup : AddCommGroup coefficientCarrier]
  [coefficientModule : Module fieldCarrier coefficientCarrier]
  [coefficientFinite : Module.Finite fieldCarrier coefficientCarrier]
  coefficient : (D.rationalInvolution.baseChange fieldCarrier).AlgebraicRepresentation coefficientCarrier
  absoluteIrreducible : Representation.IsIrreducible
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (coefficient.act (AlgebraicClosure fieldCarrier)))
  regular : IsRegularHighestWeight (r + 1) coefficient
  middleCohomology :
    letI : Algebra fieldCarrier ℂ := embedding.toAlgebra
    Nontrivial ((P).tensorCohomology (St).compactAction (St).lieAction
      (D.coefficientKRepresentation C coefficient) (D.coefficientLie coefficient) r)

attribute [instance] ClozelRationalTensorModel.fieldInstance ClozelRationalTensorModel.numberFieldInstance
  ClozelRationalTensorModel.finiteAddCommGroup ClozelRationalTensorModel.finiteModule
  ClozelRationalTensorModel.coefficientAddCommGroup ClozelRationalTensorModel.coefficientModule
  ClozelRationalTensorModel.coefficientFinite

omit [IsCMField F] in
set_option maxHeartbeats 1800000 in
private theorem nontrivial_unitaryCohomology_of_selectedFactor
    (hUnique : D.ClosedIrreducibleArchimedeanConstituentUniquenessStatement C)
    (hT₀ : IsClosedIrreducible T₀)
    {wt : ArchimedeanGL.EmbeddingIndex F → Fin (r + 1) → ℤ}
    (hCoh : IsClozelCohomologicalUnitarySummand D C hU T₀ wt)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    {ξK : Representation ℂ (J).unitary W} {ξ : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ W}
    (hξ : C.IsClozelCoefficient wt ξK ξ) :
    ∃ q : ℕ, Nontrivial (harrisUnitaryTensorCohomology
      ((S).compactAction.comp (incU).groupHom) ((S).lieAction.comp (incU).lieHom) ξK ξ q) := by
  obtain ⟨V, _, _, ρ, π, b, hGK, hIrred, hb, q, hq⟩ := hCoh W ξK ξ hξ
  let ρ' := (S).compactAction.comp (incU).groupHom
  let π' := (S).lieAction.comp (incU).lieHom
  have hgk' : (P₀).IsGKModule ρ' π' := CentralSimpleUnitaryData.isGKModule_unitaryRestriction
    (D := D) (C := C) (S).isGKModule
  obtain ⟨e, heK, heL⟩ := hUnique centralSplitTorusCharacter hU T₀ hT₀
    V ρ π b (S).archimedean ρ' π' Q.archimedeanEmbedding
    hGK hIrred hb hgk' Q.unitaryIrreducible Q.isArchimedeanEmbedding
  exact ⟨q, nontrivial_tensorCohomology_of_linearEquiv (P₀) (ξK.comp (K₀).subtype) ξ
    e heK heL q hq⟩

omit [IsCMField F] in
set_option maxHeartbeats 3800000 in
/-- Given the coefficient, constituent comparison, and rationality theorems,
construct the rational model of the selected twisted tensor factor. -/
theorem exists_clozelRationalTensorModel
    (hCoeff : ClozelRationalCoefficientStatement D C)
    (hUnique : D.ClosedIrreducibleArchimedeanConstituentUniquenessStatement C)
    (hRat : D.SimilitudeCohomologicalRationalityStatement C)
    (hD : D.IsDivision) (hpos : 3 ≤ r + 1 ∨ ∃ i, i ≠ d₀)
    (hT₀ : IsClosedIrreducible T₀)
    {wt : ArchimedeanGL.EmbeddingIndex F → Fin (r + 1) → ℤ}
    (hwt : ∀ i, StrictAnti (wt i))
    (hCoh : IsClozelCohomologicalUnitarySummand D C hU T₀ wt) :
    Nonempty (ClozelRationalTensorModel D C Q) := by
  obtain ⟨Kbase, _, _, jbase, hcoeff⟩ := hCoeff wt hwt
  have hunit := (S).archimedeanUnitarizable (Nat.succ_pos r) hD Q.maximalCompact Q.irreducible
  have hunit' := D.isHarrisEssentiallyUnitarizable_clozelMultiplierTwist C
    (S).compactAction (S).lieAction Q.exponent hunit
  have hnormalized : ∀ (K : Type) [Field K] [NumberField K] (j : K →+* ℂ) (i : Kbase →+* K),
      j.comp i = jbase →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : Module.Finite K W)
        (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W),
        Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
          (ρ.act (AlgebraicClosure K))) ∧ IsRegularHighestWeight (r + 1) ρ ∧
        letI : Algebra K ℂ := j.toAlgebra
        Nontrivial ((P).tensorCohomology (St).compactAction (St).lieAction
          (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) r) := by
    intro K _ _ j i hij
    let : Algebra K ℂ := j.toAlgebra
    obtain ⟨W, _, _, _, ρ, hirr, hreg, ⟨w, hw⟩, ξ, hξ⟩ := hcoeff K j i hij
    obtain ⟨q, hq⟩ := nontrivial_unitaryCohomology_of_selectedFactor D C Q hUnique hT₀ hCoh hξ
    let ρ' := clozelNormalizedCoefficient D ρ Q.exponent w
    let m := clozelCoefficientMultiplierExponent Q.exponent w
    have hirr' : Representation.IsIrreducible
        (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ'.act (AlgebraicClosure K))) :=
      ρ.isIrreducible_twistMultiplier m (AlgebraicClosure K) hirr
    have hreg' : IsRegularHighestWeight (r + 1) ρ' := ρ.isRegularHighestWeight_twistMultiplier m hreg
    have hq' := nontrivial_tensorCohomology_clozelNormalizedCoefficient D C ρ Q hD w hw hξ.2.2.2 q hq
    have hdeg := cmHarrisActualDegreeConcentration D C hpos j ρ' hirr' hreg'
      (St).archimedean (St).compactAction (St).lieAction (St).isGKModule (St).archimedeanIrreducible
      (St).archimedeanAdmissible hunit' q hq'
    have hi : q = r := by simpa only [Nat.add_sub_cancel] using hdeg
    exact ⟨W, inferInstance, inferInstance, inferInstance, ρ', hirr', hreg', hi ▸ hq'⟩
  obtain ⟨Wbase, _, _, _, ρbase, hirrbase, -, hbase⟩ :=
    hnormalized Kbase jbase (RingHom.id _) (by ext; rfl)
  let Ψ := D.clozelMultiplierTwistAutomorphicForms C Q.exponent ∘ₗ Q.joint.toForms
  let Ξ := Ψ ∘ₗ (St).realization.toLinearMap
  have hΞ : Function.Injective Ξ :=
    (D.clozelMultiplierTwistAutomorphicForms_injective C Q.exponent).comp
      (Q.joint.injective.comp (St).realization.injective)
  have hk (k : D.archimedeanCentralizer C) :
      Ξ ∘ₗ ((St).compactAction k).rTensor (St).finite = D.automorphicKAction C k ∘ₗ Ξ :=
    LinearMap.ext ((St).intertwinesCompact k)
  have hL (X : D.complexLieAlgebra) :
      Ξ ∘ₗ ((St).lieAction X).rTensor (St).finite = D.automorphicLie C X ∘ₗ Ξ :=
    LinearMap.ext ((St).intertwinesLie X)
  have hf (g : Gf) :
      Ξ ∘ₗ ((St).finiteAction g).lTensor (St).archimedean = D.automorphicFiniteAction C g ∘ₗ Ξ :=
    LinearMap.ext ((St).intertwinesFinite g)
  obtain ⟨K, _, _, i, j, hij, V, _, _, π, a, ha⟩ := hRat hD jbase ρbase hirrbase
    (St).archimedean (St).compactAction (St).lieAction (St).isGKModule (St).archimedeanIrreducible
    (St).finite (St).finiteAction (St).finiteIrreducible (St).finiteAdmissible Ξ hΞ hk hL hf r hbase
  obtain ⟨W, _, _, _, ρ, hirr, hreg, hmid⟩ := hnormalized K j i hij
  exact ⟨{
    fieldCarrier := K
    fieldInstance := inferInstance
    numberFieldInstance := inferInstance
    embedding := j
    finiteCarrier := V
    finiteAddCommGroup := inferInstance
    finiteModule := inferInstance
    finiteAction := π
    finiteComparison := a
    intertwinesFinite := ha
    coefficientCarrier := W
    coefficientAddCommGroup := inferInstance
    coefficientModule := inferInstance
    coefficientFinite := inferInstance
    coefficient := ρ
    absoluteIrreducible := hirr
    regular := hreg
    middleCohomology := hmid }⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
