import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket
import Langlands.Shimura.PEL.HarrisNormOneConstituentDifferential
import Langlands.Shimura.PEL.HarrisPacketSummandRestriction

/-! # The signature-matrix representation of a Harris summand -/

noncomputable section

open Algebra NumberField MeasureTheory
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.Automorphic
  Langlands.FiniteVectors
open scoped Classical InnerProductSpace Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "U" => ↥(HarrisUnitaryGroup n I d)
local notation "K" => harrisUnitaryCompact n I d
local notation "K₀" => harrisCompactFactor D C
local notation "ι" => harrisNormOnePairInclusion D C
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔲" => HarrisUnitaryLieAlgebra n I

private local instance : Fintype I := Fintype.ofFinite I
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

variable (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
  {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hK : ∀ k : D.archimedeanCentralizer C, ∀ x ∈ S, P.compactAction k x ∈ S)
  (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S)

include hP hχ hK hL

private def summandUnitarySubspace : P.NormOneUnitarySubspace where
  carrier := harrisSummandClosure P S
  closed := (S.map P.finitePart.toSubmodule.subtype).isClosed_topologicalClosure
  invariant g x hx :=
    (harrisSummandAction P hP hχ S hK hL ⟨g.val.val, g.property⟩ ⟨x, hx⟩).property

local notation "V" => summandUnitarySubspace P hP hχ S hK hL
local notation "τ" => harrisMatrixCompactAction n I d (V).chartAction
local notation "Vfin" => (FiniteVectors.subrepresentation τ).toSubmodule

private theorem summand_eq_chartSubspace :
    S = ((V).carrier.comap P.finitePart.toSubmodule.subtype) := by
  ext x
  exact ((harrisSummandClosure_projection P hP hχ S hK hL).1 x).symm

private def summandChartEquiv : Vfin ≃ₗ[ℂ] S :=
  ((V).chartFiniteEquiv hχ hP).symm.trans
    (LinearEquiv.ofEq _ _ (summand_eq_chartSubspace P hP hχ S hK hL).symm)

local notation "f" => summandChartEquiv P hP hχ S hK hL

private theorem isTopologicallyIrreducible_summandChart
    (hirr : IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
      (restrictLieAction P.lie S hL)) :
    IsTopologicallyIrreducible (V).chartAction := by
  let R := harrisSummandAction P hP hχ S hK hL
  have hR := isTopologicallyIrreducible_harrisSummandAction P hP hχ S hK hL hirr
  refine ⟨hR.1, fun W hW hstable => hR.2 W hW ?_⟩
  intro g x hx
  let g₁ : normOneUnitary σ := ⟨harrisMultiplierOneInclusion D g, g.property⟩
  let e := D.harrisNormOneGroupChart C
  have he : (V).chartAction (e g₁) x = R g x := by
    apply Subtype.ext
    rw [RealRepresentation.NormOneUnitarySubspace.chartAction_coe, e.symm_apply_apply]
    rfl
  rw [← he]
  exact hstable _ _ hx

private theorem isAdmissible_summandChart : IsAdmissibleGKModule τ := by
  let : Module.Finite ℚ A := D.finite_rat
  let : T2Space G := (σ).points_t2Space ℝ
  let : CompactSpace K := compactSpace_harrisUnitaryCompact n I d
  let e := D.harrisNormOneCompactChart C
  have he : Continuous e :=
    (continuous_subtype_val.comp (continuous_actualUnitaryPairInclusion D C)).subtype_mk _
  have he' : Continuous e.symm :=
    (e.toEquiv.toHomeomorphOfContinuousClosed he he.isClosedMap).continuous_symm
  intro m η hη
  let η₀ := η.comp e.symm.toMonoidHom
  let W := Langlands.Archimedean.intertwiners P.action K₀ m η₀
  let : FiniteDimensional ℂ W := isAdmissible_harrisCompactFactor P hχ m η₀ (hη.comp he')
  let T : gkIntertwiners τ m η →ₗ[ℂ] W :=
    { toFun := fun t => ⟨(V).carrier.subtype.comp t.val, fun k x => by
        let l := e.symm k
        have hl := t.prop l x
        change t.val (η l *ᵥ x) = (V).chartAction l.val (t.val x) at hl
        change ((t.val (η l *ᵥ x) : (V).carrier) : P.Space) =
          P.action k.val (t.val x : P.Space)
        rw [hl, RealRepresentation.NormOneUnitarySubspace.chartAction_coe]
        change P.action ((D.harrisNormOneGroupChart C).symm l.val).val.val
          (t.val x : P.Space) = _
        rw [D.harrisNormOneGroupChart_symm_compact, ← D.harrisNormOneCompactChart_val]
        change P.action (e l).val (t.val x : P.Space) = _
        rw [e.apply_symm_apply]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective T fun t t' ht => by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (congrArg (fun q : W => q.val x) ht)

local notation "κS" => (restrictCompactAction P.compactAction S hK).comp (ι).groupHom
local notation "πS" => (restrictLieAction P.lie S hL).comp (ι).lieHom
local notation "δ" => (f).symm.lieConj.toLieHom.comp πS

private theorem summandChartEquiv_compact (k : K) (x : Vfin) :
    (f) (FiniteVectors.representation τ k x) = κS k ((f) x) := by
  apply (f).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have h := (V).chartFiniteEquiv_intertwines hχ hP k (((V).chartFiniteEquiv hχ hP).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

private theorem summandChart_differentiates (Y : 𝔲) (hY : Y ∈ harrisUnitaryRealForm n I d)
    (x : Vfin) :
    HasDerivAt (fun t : ℝ => (V).chartAction (harrisUnitaryExpCurve Y hY t) (x : (V).carrier))
      (δ Y x : (V).carrier) 0 := by
  let Y₀ : {X : M // harrisArchimedeanInvolution n I d X = -X} :=
    ⟨Y.matrices, eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hY)⟩
  have hcurve (t : ℝ) : RealRepresentation.NormOneUnitarySubspace.chartExp Y₀ t =
      harrisUnitaryExpCurve Y hY t := by
    apply Subtype.ext
    apply Units.ext
    rw [RealRepresentation.NormOneUnitarySubspace.chartExp_matrix]
    funext j
    exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : I => Matrix (Fin n) (Fin n) ℂ) j)
      (continuous_apply j) (t • Y.matrices)
  have h := (V).chartAction_hasDerivAt hχ hP Y₀ (((V).chartFiniteEquiv hχ hP).symm x)
  have hx : (V).chartFiniteEquiv hχ hP (((V).chartFiniteEquiv hχ hP).symm x) = x :=
    LinearEquiv.apply_symm_apply _ _
  rw [hx] at h
  simp only [hcurve] at h
  convert h using 1
  apply Subtype.ext
  rfl

variable (hirr : IsIrreducibleGKModule (restrictCompactAction P.compactAction S hK)
  (restrictLieAction P.lie S hL))

/-- The multiplier-one Hilbert realization of a Harris summand in signature-matrix
coordinates. The differential is the transported Lie action of the summand. -/
def harrisPacketSummandMatrix :
    HarrisMatrixRealRepresentation.{u,h} n I d where
  Space := (V).carrier
  action := (V).chartAction
  continuous_action := (V).continuous_chartAction
  irreducible := isTopologicallyIrreducible_summandChart P hP hχ S hK hL hirr
  admissible := isAdmissible_summandChart P hP hχ S hK hL
  lie := δ
  isGKModule := isGKModule_of_equiv (f)
    (summandChartEquiv_compact P hP hχ S hK hL)
    (harrisNormOneGKRestriction D C _ _
      ((D.archimedeanPair C).isGKModule_restrict P.isGKModule
        (show PlaceComponent.IsStable P.compactAction P.lie S from ⟨hK, hL⟩)))
  differentiates := summandChart_differentiates P hP hχ S hK hL

local notation "R" => harrisPacketSummandMatrix P hP hχ S hK hL hirr

/-- The compact-finite space of the matrix realization identifies with the given summand. -/
def harrisPacketSummandMatrixFiniteEquiv :
    (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d (R).action)).toSubmodule
      ≃ₗ[ℂ] S := f

/-- The finite-vector identification intertwines the matrix Lie action and the restriction
of the original Lie action through the unitary pair inclusion. -/
theorem harrisPacketSummandMatrixFiniteEquiv_lie (X : 𝔲)
    (x : (FiniteVectors.subrepresentation
      (harrisMatrixCompactAction n I d (R).action)).toSubmodule) :
    harrisPacketSummandMatrixFiniteEquiv P hP hχ S hK hL hirr ((R).lie X x) =
      πS X (harrisPacketSummandMatrixFiniteEquiv P hP hχ S hK hL hirr x) := by
  change f ((f).symm (πS X (f x))) = πS X (f x)
  exact LinearEquiv.apply_symm_apply _ _

/-- The multiplier-one matrix realization inherits square integrability from the packet. -/
theorem harrisPacketSummandMatrix_discreteSeries
    (μ : Measure (normOne σ)) [μ.IsHaarMeasure] (hμ : P.HasLpCoefficients μ 2) :
    ∃ ω : Measure U, ω.IsHaarMeasure ∧ IsHarrisMatrixDiscreteSeries n I d (R).action ω := by
  let ω := Measure.map (D.harrisNormOneGroupChart C) (μ.comap (normOneUnitary σ).subtype)
  refine ⟨ω, RealRepresentation.NormOneUnitarySubspace.isHaarMeasure_chart (C := C) μ,
    (V).chartAction_unitary hP, fun x y => ?_⟩
  exact (V).memLp_chartAction_of_hasLpCoefficients hχ μ 2 hμ x.val y.val x.prop y.prop

end Langlands.Shimura.KottwitzReal
