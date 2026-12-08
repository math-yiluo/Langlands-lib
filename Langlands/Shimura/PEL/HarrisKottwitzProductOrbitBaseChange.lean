import Langlands.Shimura.PEL.HarrisKottwitzProductOrbitMaps
import Langlands.Shimura.PEL.HarrisPolarizedClassBaseChange

/-! # Base change of the local data of a Harris product orbit -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel
open GroupScheme.Tate (Index)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {S T : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T]
    [hμfinS : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu S k.val).X.hom]
    [hμetS : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu S k.val).X.hom]
    [hμfinT : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu T k.val).X.hom]
    [hμetT : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu T k.val).X.hom]
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (b : T ⟶ S)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    (huT : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(T, ⊤)))
    (U : TameLevel D p) (a : HarrisGeometricPoint T)

local notation "ψ" => D.harrisHodgePELForm C
local notation "lev" => Kp.productLevelFunctor.obj U
local notation "levelSub" => ((hodgeLevelFunctor D C).obj lev).subgroup
local notation "G" => ScalarExtensionSimilitudePoints A A (FiniteAdeles ℚ) ψ
local notation "T₀" => Over.mk a.hom
local notation "DataS" => HarrisLevelData D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility
  h (a.comp b).hom (a.comp b).finiteFibers torsionFiniteEtale huS lev
local notation "DataT" => HarrisLevelData D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility
  h a.hom a.finiteFibers torsionFiniteEtale huT lev

variable (dualData : ∀ X : PositivePolarizedAction D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
      (S := S),
    PositivePullbackDualData D C P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability P.square P.universality b X)

/-- Pull back a polarized representative at the product level using the
specified changed dual presentation. -/
abbrev productDataBaseChange (x : DataS) : DataT :=
  levelDataBaseChange D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality P.polarizationBaseChange b compatibility h a.hom a.finiteFibers
    (a.comp b).finiteFibers torsionFiniteEtale huS huT dualData lev x

local notation "pull[" x "]" => productDataBaseChange (P := P) Kp b compatibility
  dualityNaturality huS huT U a dualData x
local notation "localS[" x "]" => productInvariantOrbitLocalData Kp (P := P) hAway
  compatibility (a.comp b) torsionFiniteEtale huS (x : DataS).1 U (x : DataS).2
local notation "localT[" x "]" => productInvariantOrbitLocalData Kp (P := P) hAway
  compatibility a torsionFiniteEtale huT (x : DataT).1 U (x : DataT).2
local notation "B[" x "]" => (letI := auxiliaryStarRing D C; (x : DataS).1.actionObj.abelianScheme)
local notation "bcP[" x "]" => Tate.PrimeAdic.rationalBaseChange b (B[x]) T₀ p
local notation "bcA[" x "]" => Tate.rationalBaseChange b (B[x]) T₀ (fun m => m.Coprime p)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2400 in
/-- The actual prime and away base-change maps carry the pulled-back local
data back to the data at the image point. -/
theorem productDataBaseChange_localData (x : DataS) :
    ((bcP[x]) '' (localT[pull[x]]).1,
      TameOrbit.postcomp (bcA[x]) (localT[pull[x]]).2) = localS[x] := by
  let := auxiliaryStarRing D C
  let X := x.1
  let B := B[x]
  let W : DualWitness B := ⟨X.hasDual, X.geometry, X.inversePoincare, X.evaluation⟩
  let dual := dualData X
  let Wb : DualWitness ((baseChange b).obj B) :=
    ⟨dual.hasDual, dual.geometry, dual.inversePoincare, dual.evaluation⟩
  let i := X.actionObj.action
  let j := (rationalBaseChangeEnd b B).comp i
  let μ : B ⟶ W.dual P := X.polarization
  let μb := W.pullbackMap P b Wb μ
  let F := Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
    W.inverseBundle W.evaluation compatibility μ h i A ψ (a.comp b).hom
  let Fb := Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability Wb.hasDual Wb.geometry
    Wb.inverseBundle Wb.evaluation compatibility μb h j A ψ a.hom
  let : MulAction Gᵐᵒᵖ F := Tate.weilAdelicFrameRightAction P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
    W.inverseBundle W.evaluation compatibility μ h i A ψ (a.comp b).hom
  let : MulAction Gᵐᵒᵖ Fb := Tate.weilAdelicFrameRightAction P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability Wb.hasDual Wb.geometry
    Wb.inverseBundle Wb.evaluation compatibility μb h j A ψ a.hom
  let frameBC : Fb ≃ F := Tate.weilAdelicFrameBaseChange b B P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.universality
    W.hasDual W.geometry W.inverseBundle W.evaluation Wb.hasDual Wb.geometry
    Wb.inverseBundle Wb.evaluation compatibility μ h i A ψ a.hom
  let f : F := Quotient.out x.2.1
  let fb := frameBC.symm f
  have hf : x.2.1 = RightOrbit.mk levelSub f := (Quotient.out_eq x.2.1).symm
  have hfb : (pull[x]).2.1 = RightOrbit.mk levelSub fb := by
    let orbitBC : RightOrbit Fb levelSub ≃ RightOrbit F levelSub :=
      Tate.weilAdelicFrameRightOrbitBaseChange b B P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.universality
      W.hasDual W.geometry W.inverseBundle W.evaluation Wb.hasDual Wb.geometry
      Wb.inverseBundle Wb.evaluation compatibility μ h i A ψ a.hom levelSub
    have hbc : (pull[x]).2.1 = orbitBC.symm x.2.1 := rfl
    have hv : orbitBC.symm (RightOrbit.mk levelSub f) = RightOrbit.mk levelSub fb := rfl
    exact hbc.trans ((congrArg orbitBC.symm hf).trans hv)
  have hdS : localS[x] = projectedTateLocalData Dat U B (Over.mk (a.comp b).hom) (fun z => f.1 z) := by
    change productOrbitLocalData D C p Kp U hAway P W μ compatibility i (a.comp b).hom x.2.1 = _
    rw [hf]
    exact fullFrameLocalData_eq_projectedTateLocalData Dat U B (Over.mk (a.comp b).hom)
      P W compatibility hAway (homToHom0 μ) i f
  have hdT : localT[pull[x]] =
      projectedTateLocalData Dat U ((baseChange b).obj B) T₀ (fun z => fb.1 z) := by
    let data := productOrbitLocalData D C p Kp U hAway P Wb μb compatibility j a.hom
    let l : RightOrbit Fb levelSub := (pull[x]).2.1
    have hl : l = RightOrbit.mk levelSub fb := hfb
    exact (congrArg data hl).trans
      (fullFrameLocalData_eq_projectedTateLocalData Dat U ((baseChange b).obj B) T₀
        P Wb compatibility hAway (homToHom0 μb) j fb)
  let bcF := Tate.rationalBaseChange b B T₀ (fun _ => True)
  have he : bcF ∘ (fun z => fb.1 z) = fun z => f.1 z := by
    funext z
    exact bcF.apply_symm_apply (f.1 z)
  have hd := projectedTateLocalData_baseChange Dat U B T₀ b (fun z => fb.1 z)
  rw [he] at hd
  let move (d : Set (Tate.PrimeAdic.Rational ((baseChange b).obj B) T₀ p) ×
      TameOrbit U (Tate.RationalAway ((baseChange b).obj B) T₀ p)) :=
    ((bcP[x]) '' d.1, TameOrbit.postcomp (bcA[x]) d.2)
  exact (congrArg move hdT).trans (hd.symm.trans hdS.symm)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
