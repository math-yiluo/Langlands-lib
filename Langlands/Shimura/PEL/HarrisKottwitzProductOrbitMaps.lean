import Langlands.Shimura.PEL.HarrisKottwitzProductOrbitLocalData
import Langlands.Shimura.PEL.HarrisKottwitzProjectedTateData
import Langlands.Shimura.PEL.HarrisPolarizedWeilTower

/-!
# Maps on fixed Harris product-level orbits
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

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
    (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (a : HarrisGeometricPoint S)
    (htor : TorsionFiniteEtaleStatement.{0})
    (hu : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    [hμfin : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu S k.val).X.hom]
    [hμet : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu S k.val).X.hom]

local notation "Obj" => PositivePolarizedAction D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S)
local notation "T" => Over.mk a.hom
local notation "Af" => FiniteAdeles ℚ
local notation "ψ" => D.harrisHodgePELForm C
local notation "G" => ScalarExtensionSimilitudePoints A A Af ψ
local notation "act[" X "]" =>
  (letI := auxiliaryStarRing D C; ((X : Obj).actionObj : RationalAlgebraAction S A))
local notation "B[" X "]" => (act[X]).abelianScheme
local notation "i[" X "]" => (act[X]).action
local notation "W[" X "]" => letI := auxiliaryStarRing D C
  DualWitness.mk (X).hasDual (X).geometry (X).inversePoincare (X).evaluation
local notation "μ[" X "]" => (letI := auxiliaryStarRing D C; (X).polarization)
local notation "F[" X "]" => letI := auxiliaryStarRing D C
  Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability (X).hasDual (X).geometry
  (X).inversePoincare (X).evaluation compatibility μ[X] h i[X] A ψ a.hom
local notation "right[" X "]" => letI := auxiliaryStarRing D C
  Tate.weilAdelicFrameRightAction P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  (X).hasDual (X).geometry (X).inversePoincare (X).evaluation compatibility μ[X] h i[X] A ψ a.hom
local notation "lev[" U "]" => (hodgeLevelFunctor D C).obj (Kp.productLevelFunctor.obj U)
local notation "Level[" X "," U "]" =>
  letI := auxiliaryStarRing D C
  (PolarizedWeilLevel.levelTower P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability P.square P.universality compatibility h A ψ a.hom
    a.finiteFibers htor hu X).obj (lev[U])
local notation "rawLocal[" X "," U "]" => productOrbitLocalData D C p Kp U hAway P W[X] μ[X]
  compatibility i[X] a.hom
local notation "projected[" X "," U "]" => projectedTateLocalData Dat U B[X] T

include hAway in
/-- Local data of a fixed rational Weil level at the Harris product subgroup. -/
def productInvariantOrbitLocalData (X : Obj) (U : TameLevel D p) (x : Level[X,U]) :
    Set (Tate.PrimeAdic.Rational B[X] T p) × TameOrbit U (Tate.RationalAway B[X] T p) :=
  rawLocal[X,U] x.val

local notation "localData[" X "," U "]" =>
  productInvariantOrbitLocalData Kp (P := P) hAway compatibility a htor hu X U

/-- The prime lattice image and away orbit determine the fixed level. -/
theorem productInvariantOrbitLocalData_injective (X : Obj) (U : TameLevel D p) :
    Function.Injective (localData[X,U]) := by
  let : MulAction Gᵐᵒᵖ F[X] := right[X]
  intro x y he
  let f : F[X] := Quotient.out x.val
  let g : F[X] := Quotient.out y.val
  have hf : RightOrbit.mk (lev[U]).subgroup f = x.val := Quotient.out_eq x.val
  have hg : RightOrbit.mk (lev[U]).subgroup g = y.val := Quotient.out_eq y.val
  have hfg := (congrArg (rawLocal[X,U]) hf).trans
    (he.trans (congrArg (rawLocal[X,U]) hg).symm)
  have heq := (productFrameOrbit_eq_iff_localData D C p Kp U hAway P
    W[X] μ[X] compatibility i[X] a.hom f g).mpr hfg
  exact Subtype.ext (hf.symm.trans (heq.trans hg))

private theorem productInvariantOrbitLocalData_rep (X : Obj) (U : TameLevel D p)
    (l : Level[X,U]) (f : F[X])
    (hf : letI : MulAction Gᵐᵒᵖ F[X] := right[X]; l.val = RightOrbit.mk (lev[U]).subgroup f) :
    localData[X,U] l = projected[X,U] (fun z => f.1 z) := by
  let : MulAction Gᵐᵒᵖ F[X] := right[X]
  exact (congrArg (rawLocal[X,U]) hf).trans
    (fullFrameLocalData_eq_projectedTateLocalData Dat U B[X] T P W[X] compatibility hAway
      (Langlands.Rationalization.ofHom μ[X]) i[X] f)

variable (additivity : PositivePairAdditivity D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S))
  (X Y : PositivePolarizedAction D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S))
  (U : TameLevel D p)

local notation "levelIso" => PolarizedWeilLevel.levelIso P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility h A ψ
  a.hom a.finiteFibers htor hu additivity X Y (lev[U])
local notation "Multiple" => PolarizedWeilLevel.Multiple P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality additivity X Y
local notation "frameIso" => Tate.weilAdelicFrameIsogeny P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability X.hasDual Y.hasDual X.geometry Y.geometry
  X.inversePoincare X.evaluation Y.inversePoincare Y.evaluation (additivity X Y)
  μ[X] μ[Y] compatibility rationalWeilFunctoriality h i[X] i[Y] A ψ a.hom
local notation "frameIsoRight" => Tate.weilAdelicFrameIsogeny_right P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability X.hasDual Y.hasDual X.geometry
  Y.geometry X.inversePoincare X.evaluation Y.inversePoincare Y.evaluation (additivity X Y)
  μ[X] μ[Y] compatibility rationalWeilFunctoriality h i[X] i[Y] A ψ a.hom

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 2200 in
/-- Rational isogeny transport carries the marked prime lattice and the away
orbit by its underlying prime and away Tate maps. -/
theorem productInvariantOrbitLocalData_levelIso
    (q : ℚˣ) (e : act[X] ≅ act[Y])
    (he : letI := auxiliaryStarRing D C; Multiple q e)
    (l : Level[X,U]) :
    letI := auxiliaryStarRing D C
    localData[Y,U] (levelIso q e he l) =
      ((Tate.PrimeAdic.rationalHomMap T p (RationalAlgebraAction.underlyingIso e).hom) ''
          (localData[X,U] l).1,
        TameOrbit.postcomp (Tate.rationalHomMap T (fun m => m.Coprime p)
          (RationalAlgebraAction.underlyingIso e).hom) (localData[X,U] l).2) := by
  let := auxiliaryStarRing D C
  let : MulAction Gᵐᵒᵖ F[X] := right[X]
  let : MulAction Gᵐᵒᵖ F[Y] := right[Y]
  let f : F[X] := Quotient.out l.val
  have hf : l.val = RightOrbit.mk (lev[U]).subgroup f := (Quotient.out_eq l.val).symm
  let r := RationalAlgebraAction.underlyingIso e
  let hir := RationalAlgebraAction.intertwines e.hom
  let g := frameIso q r hir he f
  let Fmap := RightOrbit.map (lev[U]).subgroup (frameIso q r hir he)
    (frameIsoRight q r hir he)
  have hg : (levelIso q e he l).val = RightOrbit.mk (lev[U]).subgroup g := congrArg Fmap hf
  have hd := productInvariantOrbitLocalData_rep Kp (P := P) hAway compatibility a htor hu X U l f hf
  have hd' := productInvariantOrbitLocalData_rep Kp (P := P) hAway compatibility a htor hu Y U
    (levelIso q e he l) g hg
  have hh := projectedTateLocalData_hom Dat U B[X] T B[Y] r.hom (fun z => f.1 z)
  let move (d : Set (Tate.PrimeAdic.Rational B[X] T p) × TameOrbit U (Tate.RationalAway B[X] T p)) :=
    ((Tate.PrimeAdic.rationalHomMap T p r.hom) '' d.1,
      TameOrbit.postcomp (Tate.rationalHomMap T (fun m => m.Coprime p) r.hom) d.2)
  exact hd'.trans (hh.trans (congrArg move hd.symm))

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
