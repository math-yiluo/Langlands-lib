import Langlands.AbelianScheme.Tate.PrimeTransport
import Langlands.AbelianScheme.Tate.WeilGeometricTransportProof
import Langlands.Shimura.PEL.HarrisKottwitzFullFrameOrbit
import Langlands.Shimura.PEL.HarrisKottwitzPrimeFrameLattice
import Langlands.Shimura.PEL.HarrisPolarizedWeilTower

/-! # Local data of a Harris product-level orbit -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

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

variable (P : Prerequisites.{0}) {S : Scheme.{0}} [QuasiSeparatedSpace S] {X : AbelianScheme S}
    (W : DualWitness X) (mu : X ⟶ W.dual P) (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (i : A →ₐ[ℚ] End0 X) {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ S)

local notation "T" => Over.mk s
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
  W.evaluation compatibility mu h i A (D.harrisHodgePELForm C) s
local notation "rightAction" => Tate.weilAdelicFrameRightAction P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility mu h i A (D.harrisHodgePELForm C) s
local notation "SourceGroup" => ScalarExtensionSimilitudePoints A A Af (D.harrisHodgePELForm C)
local notation "LevelSub" => ((hodgeLevelFunctor D C).obj (Kp.productLevelFunctor.obj U)).subgroup
local notation "localData" => fullFrameLocalData D C p hAway P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility T (homToHom0 mu) i Dat U
local notation "scalarEquiv" => D.harrisFiniteAdelicScalarExtensionContinuousEquiv
  (D.harrisHodgePELUnit C) (D.harrisHodgePELUnit_skew C)
local notation "factors" => splitWeilHom0Frame p hAway P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
  W.inverseBundle W.evaluation compatibility T (homToHom0 mu) A i A (D.harrisHodgePELForm C)

omit [IsCMField K] in
/-- Equality of product-level orbits is equality of their prime lattice
images and their away level orbits. -/
theorem productFrameOrbit_eq_iff_localData (f g : F) :
    letI : MulAction SourceGroupᵐᵒᵖ F := rightAction
    RightOrbit.mk LevelSub f = RightOrbit.mk LevelSub g ↔ localData f = localData g := by
  let : MulAction SourceGroupᵐᵒᵖ F := rightAction
  have hl := fullFrameLocalData_eq_iff D C p hAway P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
    W.inverseBundle W.evaluation compatibility T (homToHom0 mu) i Kp U f g
  rw [RightOrbit.mk_eq_mk, hl]
  constructor
  · rintro ⟨u, hu, rfl⟩
    let z := (scalarEquiv).symm u
    refine ⟨z, (hodgeLevelFunctor_obj_mem D C _ z).mp ?_, ?_⟩
    · simpa only [z, ContinuousMulEquiv.apply_symm_apply] using hu
    · intro x
      have hz : (scalarEquiv) z = u := (scalarEquiv).apply_symm_apply u
      rw [← hz]
      rfl
  · rintro ⟨u, hu, hfg⟩
    refine ⟨(scalarEquiv) u, (hodgeLevelFunctor_obj_mem D C _ u).mpr hu, ?_⟩
    apply Subtype.ext
    exact LinearEquiv.ext hfg

/-- Local data extracted from an actual full Harris orbit at a product
level. The construction is independent of the frame representative. -/
def productOrbitLocalData :
    letI : MulAction SourceGroupᵐᵒᵖ F := rightAction
    RightOrbit F LevelSub → Set (Tate.PrimeAdic.Rational X T p) × TameOrbit U (Tate.RationalAway X T p) := by
  let : MulAction SourceGroupᵐᵒᵖ F := rightAction
  exact Quotient.lift (fun f : F => localData f) (fun f g hfg =>
    (productFrameOrbit_eq_iff_localData D C p Kp U hAway P W mu compatibility i s f g).mp
      (Quotient.sound hfg))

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
local notation "primeHu" => fun k =>
  hu (TateTwist.Divisibility.primePowerIndex (fun _ => True) p (fun _ => trivial) k)
local notation "toPrime" => GroupScheme.Tate.PrimeComparison.rationalFullToPrime X.toGrp T p
local notation "splitSource" => adelicTensorPrimeAwayEquiv p A

omit [IsCMField K] in
/-- The prime lattice of a monodromy-fixed orbit is stable under every
geometric path from the base point to itself. -/
theorem productOrbit_primeFrameLattice_invariant (f : F)
    (hf :
      letI : MulAction SourceGroupᵐᵒᵖ F := rightAction
      letI : MulAction (FundamentalGroup s hs) F := leftAction
      letI : SMulCommClass (FundamentalGroup s hs) SourceGroupᵐᵒᵖ F := commAction
      RightOrbit.mk LevelSub f ∈ MulAction.fixedPoints (FundamentalGroup s hs)
        (RightOrbit F LevelSub))
    (γ : FundamentalGroup s hs) (y : Tate.PrimeAdic.Rational X T p) :
    Tate.PrimeAdic.rationalTransport htor X p primeHu γ.asIso y ∈
        primeFrameLattice D C p Dat X T i (factors f).1.1.1 ↔
      y ∈ primeFrameLattice D C p Dat X T i (factors f).1.1.1 := by
  let : MulAction SourceGroupᵐᵒᵖ F := rightAction
  let : MulAction (FundamentalGroup s hs) F := leftAction
  let : SMulCommClass (FundamentalGroup s hs) SourceGroupᵐᵒᵖ F := commAction
  let g : F := γ • f
  have hfg : RightOrbit.mk LevelSub f = RightOrbit.mk LevelSub g := (hf γ).symm
  have hdata := (productFrameOrbit_eq_iff_localData D C p Kp U hAway P W mu
    compatibility i s f g).mp hfg
  let tr := Tate.PrimeAdic.rationalTransport htor X p primeHu γ.asIso
  have hproj (e : F) (z : Af ⊗[ℚ] A) :
      (factors e).1.1.1 (splitSource z).1 = toPrime (e.1 z) :=
    congrArg Prod.fst ((factors e).2 z)
  have htr (x : ℚ_[p] ⊗[ℚ] A) : (factors g).1.1.1 x = tr ((factors f).1.1.1 x) := by
    let z := (splitSource).symm (x, 0)
    have hz : splitSource z = (x, 0) := (splitSource).apply_symm_apply _
    have hg : g.1 z = Tate.rationalFullTransport htor X hu γ.asIso (f.1 z) := rfl
    have hp := hproj g z
    rw [hg, Tate.PrimeComparison.rationalFullToPrime_transport,
      ← hproj f z, hz] at hp
    exact hp
  have heq : ((fun x => (factors f).1.1.1 x) '' (Dat.lattice : Set _)) =
      (fun x => (factors g).1.1.1 x) '' (Dat.lattice : Set _) := congrArg Prod.fst hdata
  change tr y ∈ (primeFrameLattice D C p Dat X T i (factors f).1.1.1 : Set _) ↔
    y ∈ (primeFrameLattice D C p Dat X T i (factors f).1.1.1 : Set _)
  rw [coe_primeFrameLattice]
  conv_lhs => rw [heq]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, tr.injective ((htr x).symm.trans hxy)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, htr x⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
