import Langlands.AbelianScheme.Tate.PrimeReplacementRealization
import Langlands.Shimura.PEL.HarrisKottwitzProductOrbitLocalData

/-! # Realization of a Harris product-level prime lattice -/

open CategoryTheory AlgebraicGeometry

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL HarrisPolarizedWeilLevel
open GroupScheme.Tate (Index)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (p : ℕ) [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (U : TameLevel D p)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

variable (P : Prerequisites.{0}) {S : Scheme.{0}} [QuasiSeparatedSpace S] [IsLocallyNoetherian S]
    [ConnectedSpace S] {X : AbelianScheme S} (W : DualWitness X) (mu : X ⟶ W.dual P)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (i : A →ₐ[ℚ] End0 X)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : Spec (.of Ω) ⟶ S)

local notation "T" => Over.mk s
local notation "F" => Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
  W.evaluation compatibility mu h i A (D.harrisHodgePELForm C) s
local notation "rightAction" => Tate.weilAdelicFrameRightAction P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility mu h i A (D.harrisHodgePELForm C) s
local notation "SourceGroup" => ScalarExtensionSimilitudePoints A A (FiniteAdeles ℚ)
  (D.harrisHodgePELForm C)
local notation "LevelSub" => ((hodgeLevelFunctor D C).obj (Kp.productLevelFunctor.obj U)).subgroup
local notation "factors" => splitWeilHom0Frame p hAway P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility T (homToHom0 mu) A i A (D.harrisHodgePELForm C)

variable (hs : ∀ Y : Cover S, Finite (Fiber s Y))
    (htor : TorsionFiniteEtaleStatement.{0})
    (hu : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    [hμfin : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu S k.val).X.hom]
    [hμet : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu S k.val).X.hom]

local notation "leftAction" => Tate.weilAdelicFrameMonodromyAction P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability compatibility
  rationalWeilGeometricTransport W.hasDual W.geometry W.inverseBundle W.evaluation
  mu h i A (D.harrisHodgePELForm C) s hs htor hu (hμfin := hμfin) (hμet := hμet)
local notation "commAction" => Tate.weilAdelicFrameActionsComm P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability compatibility
  rationalWeilGeometricTransport W.hasDual W.geometry W.inverseBundle W.evaluation
  mu h i A (D.harrisHodgePELForm C) s hs htor hu (hμfin := hμfin) (hμet := hμet)

/-- Realize the prime lattice of a geometrically fixed product-level frame
orbit, with the original away integral Tate image. -/
def realizeProductOrbitPrimeLattice (hmu : W.IsPolarization P mu) (f : F)
    (hf :
      letI : MulAction SourceGroupᵐᵒᵖ F := rightAction
      letI : MulAction (FundamentalGroup s hs) F := leftAction
      letI : SMulCommClass (FundamentalGroup s hs) SourceGroupᵐᵒᵖ F := commAction
      RightOrbit.mk LevelSub f ∈ MulAction.fixedPoints (FundamentalGroup s hs)
        (RightOrbit F LevelSub)) :
    Tate.PrimeReplacementRealization X p s h
      (primeFrameLattice D C p Dat X T i (factors f).1.1.1) := by
  let M := primeFrameLattice D C p Dat X T i (factors f).1.1.1
  let : Submodule.IsLattice ℚ_[p] M :=
    ⟨primeFrameLattice_fg D C p Dat X T i (factors f).1.1.1,
      primeFrameLattice_span D C p Dat X T i (factors f).1.1.1⟩
  exact Tate.realizePolarizedPrimeReplacementLattice X p s h M hs htor hu P W mu hmu
    (productOrbit_primeFrameLattice_invariant D C p Kp U hAway P W mu compatibility i s
      hs htor hu f hf)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
