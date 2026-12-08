import Langlands.Shimura.PEL.HarrisKottwitzIntegralProductFrame
import Langlands.Shimura.PEL.HarrisKottwitzProjectedTateData
import Langlands.Shimura.PEL.HarrisKottwitzProductOrbitLocalData
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricPathProof

/-! # Tame level from a fixed Harris product-level orbit -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField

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
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S] [IsLocallyNoetherian S]
    [ConnectedSpace S]
    [hμfin : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu S k.val).X.hom]
    [hμet : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu S k.val).X.hom]
    {b : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (s : S ⟶ Spec (.of K))
    (X : HarrisKottwitzPrimeLocalTuple Dat P b) (μ : X.abelian ⟶ X.dualWitness.dual P)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (U : TameLevel D p)

local notation "B" => X.abelian
local notation "W" => X.dualWitness
local notation "i" => X.rationalAction
local notation "ψ" => D.harrisHodgePELForm C
local notation "hu" => cmBaseTorsionUnit s
local notation "G" => ScalarExtensionSimilitudePoints A A (FiniteAdeles ℚ) ψ
local notation "LevelSub" => ((hodgeLevelFunctor D C).obj (Kp.productLevelFunctor.obj U)).subgroup
local notation "F[" a "]" => Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility μ h i A ψ (a).hom
local notation "rightAct[" a "]" => Tate.weilAdelicFrameRightAction P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility μ h i A ψ (a).hom
local notation "LevelAt[" a "]" => Tate.WeilAdelicLevel P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability compatibility rationalWeilGeometricTransport
  (W).hasDual (W).geometry (W).inverseBundle (W).evaluation μ h i A ψ
  (a).hom (a).finiteFibers torsionFiniteEtale hu LevelSub
local notation "moveOrbit" => Tate.weilAdelicLevelTransport P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability compatibility
  rationalWeilGeometricTransport (W).hasDual (W).geometry (W).inverseBundle (W).evaluation
  μ h i A ψ torsionFiniteEtale hu
local notation "moveFrame" => Tate.weilAdelicFrameTransport P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability compatibility
  rationalWeilGeometricTransport (W).hasDual (W).geometry (W).inverseBundle (W).evaluation
  μ h i A ψ torsionFiniteEtale hu
local notation "moveFrameRight" => Tate.weilAdelicFrameTransport_right P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability compatibility
  rationalWeilGeometricTransport (W).hasDual (W).geometry (W).inverseBundle (W).evaluation
  μ h i A ψ torsionFiniteEtale hu
local notation "dataAt[" a "]" => productOrbitLocalData D C p Kp U hAway P W μ compatibility i (a).hom
local notation "parts[" a "]" => splitWeilHom0Frame p hAway P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
  (W).inverseBundle (W).evaluation compatibility (Over.mk (a).hom) (homToHom0 μ) A i A ψ

omit [IsLocallyNoetherian S] [ConnectedSpace S] in
set_option maxHeartbeats 1300000 in
/-- The away orbit projected from a fixed product level commutes with path transport. -/
theorem productOrbitAwayData_path {a t : HarrisGeometricPoint S}
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor t.hom t.finiteFibers)
    (l : LevelAt[a]) :
    (dataAt[t] (moveOrbit LevelSub γ l).1).2 =
      TameOrbit.postcomp (X.awayPath γ) (dataAt[a] l.1).2 := by
  let : MulAction Gᵐᵒᵖ F[a] := rightAct[a]
  let : MulAction Gᵐᵒᵖ F[t] := rightAct[t]
  let f : F[a] := Quotient.out l.1
  let g : F[t] := moveFrame γ f
  have hf : l.1 = RightOrbit.mk LevelSub f := (Quotient.out_eq l.1).symm
  have hg : (moveOrbit LevelSub γ l).1 = RightOrbit.mk LevelSub g :=
    congrArg (RightOrbit.map LevelSub (moveFrame γ) (moveFrameRight γ)) hf
  have hdf := fullFrameLocalData_eq_projectedTateLocalData Dat U B (Over.mk a.hom)
    P W compatibility hAway (homToHom0 μ) i f
  have hdg := fullFrameLocalData_eq_projectedTateLocalData Dat U B (Over.mk t.hom)
    P W compatibility hAway (homToHom0 μ) i g
  have hd := projectedTateLocalData_path Dat U B torsionFiniteEtale hu γ (fun x => f.1 x)
  rw [hg, hf]
  exact (congrArg Prod.snd hdg).trans ((congrArg Prod.snd hd).trans
    (congrArg (TameOrbit.postcomp (X.awayPath γ)) (congrArg Prod.snd hdf).symm))

variable (a : HarrisGeometricPoint S)

private def geometricPath (t : HarrisGeometricPoint S) :
    fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor t.hom t.finiteFibers :=
  Classical.choice (geometricPathExists a.hom t.hom a.finiteFibers t.finiteFibers)

local notation "atPoint[" t "," l "]" => moveOrbit LevelSub (geometricPath a t) l
local notation "moveTrans" => Tate.weilAdelicLevelTransport_trans P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability compatibility
  rationalWeilGeometricTransport (W).hasDual (W).geometry (W).inverseBundle (W).evaluation
  μ h i A ψ torsionFiniteEtale hu
local notation "moveIndependent" => Tate.weilAdelicLevelTransport_path_independent P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability compatibility
  rationalWeilGeometricTransport (W).hasDual (W).geometry (W).inverseBundle (W).evaluation
  μ h i A ψ torsionFiniteEtale hu
local notation "moveRefl" => Tate.weilAdelicLevelTransport_refl P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability compatibility
  rationalWeilGeometricTransport (W).hasDual (W).geometry (W).inverseBundle (W).evaluation
  μ h i A ψ torsionFiniteEtale hu

set_option maxHeartbeats 1500000 in
/-- Recover the tame away level from a monodromy-fixed product orbit. The
polarization scalar changes the twist coordinate and preserves the frame map. -/
def awayLevelOfProductOrbit (l : LevelAt[a]) (q : ℚˣ)
    (hq : homPToHom0 p B ((W).dual P) X.polarization = (q : ℚ) • homToHom0 μ) :
    X.AwayLevel hAway compatibility U where
  orbit t := (dataAt[t] (atPoint[t,l]).1).2
  represented t := by
    let : MulAction Gᵐᵒᵖ F[t] := rightAct[t]
    let f : F[t] := Quotient.out (atPoint[t,l]).1
    have hf : (atPoint[t,l]).1 = RightOrbit.mk LevelSub f := (Quotient.out_eq (atPoint[t,l]).1).symm
    let e := (parts[t] f).1.2
    let e' := rescaleAwayWeilFrame hAway (P := P) W compatibility (Over.mk t.hom) i ψ q e
    let R := PrimeToFiniteAdeles p
    let T := Over.mk t.hom
    let := scalarExtensionAlgebraModule A A R
    let := Tate.primeToFiniteAdeleAlgebraModule B T hAway i
    let := GroupScheme.Tate.primeToFiniteAdeleModule (B).toGrp T hAway
    let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ(T.left, ⊤) hAway
    let c (lam : Hom0 B ((W).dual P)) : Prop :=
      FormCompatible ((ψ).baseChange R) (awayAdelicWeilAlongHom0BilinearMap P.preservation
        P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
        (W).hasDual (W).geometry (W).inverseBundle (W).evaluation compatibility T lam hAway) e.1
    refine ⟨⟨e.1, (congrArg c hq).mpr e'.2⟩, ?_⟩
    rw [hf]
    rfl
  transport {t u} γ := by
    have htu : moveOrbit LevelSub γ (atPoint[t,l]) = atPoint[u,l] := by
      change ((moveOrbit LevelSub (geometricPath a t)).trans (moveOrbit LevelSub γ)) l = _
      rw [← moveTrans LevelSub, moveIndependent LevelSub _ (geometricPath a u)]
    change TameOrbit.postcomp (X.awayPath γ) (dataAt[t] (atPoint[t,l]).1).2 =
      (dataAt[u] (atPoint[u,l]).1).2
    rw [← productOrbitAwayData_path Kp s X μ hAway compatibility U γ (atPoint[t,l]), htu]

set_option maxHeartbeats 850000 in
/-- At the original point the reconstructed level is the second local datum
of the given product orbit. -/
theorem awayLevelOfProductOrbit_origin (l : LevelAt[a]) (q : ℚˣ)
    (hq : homPToHom0 p B ((W).dual P) X.polarization = (q : ℚ) • homToHom0 μ) :
    (awayLevelOfProductOrbit Kp s X μ hAway compatibility U a l q hq).orbit a = (dataAt[a] l.1).2 := by
  change (dataAt[a] (atPoint[a,l]).1).2 = _
  let e := Iso.refl (fiberFunctor a.hom a.finiteFibers)
  have hr : moveOrbit LevelSub e = Equiv.refl LevelAt[a] := moveRefl LevelSub
  have he : moveOrbit LevelSub (geometricPath a a) = Equiv.refl LevelAt[a] :=
    (moveIndependent LevelSub _ e).trans hr
  exact congrArg (fun r : LevelAt[a] ≃ LevelAt[a] => (dataAt[a] (r l).1).2) he

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
