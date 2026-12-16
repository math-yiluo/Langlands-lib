import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayTransportTate
import Langlands.Shimura.PEL.HarrisKottwitzVirtualIsogeny
import Langlands.AbelianScheme.Tate.AwayAdelicTransport
import Langlands.AbelianScheme.Tate.WeilHom0Pullback

/-! # Pulling away frames back along a rational identification -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct

namespace VirtualAway

universe u
variable {R : Scheme.{u}} {X Y : AbelianScheme R} (T : Over R)
    {p : ℕ} {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

local notation "H" => Tate.rationalHomMap T (fun m => m.Coprime p)

theorem tateIso_intertwines (e : Rationalization.of X ≅ Rationalization.of Y)
    {a : Hom0 X X} {b : Hom0 Y Y} (he : comp0 _ _ _ a e.hom = comp0 _ _ _ e.hom b)
    (x : Tate.RationalAway X T p) :
    Tate.primeToFiniteAdeleIso T hAway e (H a x) = H b (Tate.primeToFiniteAdeleIso T hAway e x) := by
  have h₁ := LinearMap.congr_fun (Tate.rationalHomMap_comp T (fun m => m.Coprime p) a e.hom) x
  exact h₁.symm.trans ((congrArg (fun u : Hom0 X Y => H u x) he).trans
    (LinearMap.congr_fun (Tate.rationalHomMap_comp T (fun m => m.Coprime p) e.hom b) x))

variable [QuasiSeparatedSpace R] (P : Prerequisites.{u}) (W : DualWitness X)
    (compatibility : RelativeFiniteWeilTransitionStatement.{u})

/-- The away Weil form with a specified rational dual-valued homomorphism. -/
abbrev weilForm (lam : Hom0 X (W.dual P)) :=
  awayAdelicWeilAlongHom0BilinearMap P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
    W.evaluation compatibility T lam hAway

theorem weilForm_pullback (W' : DualWitness Y) (e : Rationalization.of X ≅ Rationalization.of Y)
    (lam : Hom0 Y (W'.dual P)) (x y : Tate.RationalAway X T p) :
    weilForm T hAway P W compatibility (W.rationalPullback P W' e.hom lam) x y =
      weilForm T hAway P W' compatibility lam (Tate.primeToFiniteAdeleIso T hAway e x)
        (Tate.primeToFiniteAdeleIso T hAway e y) :=
  (rationalWeilAlongHom0BilinearMap_pullback P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W.hasDual W'.hasDual W.geometry W'.geometry
    W.inverseBundle W.evaluation W'.inverseBundle W'.evaluation (W.additivity P W') compatibility
    rationalWeilFunctoriality T (fun m => m.Coprime p) e.hom lam x y).symm

theorem weilForm_symm (W' : DualWitness Y) (e : Rationalization.of X ≅ Rationalization.of Y)
    {lam : Hom0 X (W.dual P)} (mu : Hom0 Y (W'.dual P))
    (he : lam = W.rationalPullback P W' e.hom mu) (x y : Tate.RationalAway Y T p) :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule X.toGrp T hAway
    letI := GroupScheme.Tate.primeToFiniteAdeleModule Y.toGrp T hAway
    let f := Tate.primeToFiniteAdeleIso T hAway e
    weilForm T hAway P W compatibility lam (f.symm x) (f.symm y) =
      weilForm T hAway P W' compatibility mu x y := by
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.toGrp T hAway
  let := GroupScheme.Tate.primeToFiniteAdeleModule Y.toGrp T hAway
  dsimp only
  rw [he, weilForm_pullback, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end VirtualAway

namespace VirtualDatum
open VirtualAway
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {X Y : VirtualDatum C P v r}

local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "H" => Tate.rationalHomMap pt (fun m => m.Coprime p)

/-- Transport a matching frame along an equivariant isomorphism pulling
back the specified family of forms. -/
theorem MatchesAway.pullback {δ : D.rationalInvolution.PrimeToPoints p}
    {b : PrimeToFinitePlace p → End0 X.abelian} {c : PrimeToFinitePlace p → End0 Y.abelian}
    (hy : Y.MatchesAway hAway compatibility δ c)
    (e : Rationalization.of X.abelian ≅ Rationalization.of Y.abelian)
    (he : X.Intertwines Y e.hom)
    (hl : ∀ w, X.changeForm (b w) = X.dualWitness.rationalPullback P Y.dualWitness e.hom
      (Y.changeForm (c w))) : X.MatchesAway hAway compatibility δ b := by
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp pt hAway
  let := GroupScheme.Tate.primeToFiniteAdeleModule Y.abelian.toGrp pt hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((pt).left, ⊤) hAway
  let f := Tate.primeToFiniteAdeleIso pt hAway e
  obtain ⟨η, s, ha, hg, hpair⟩ := hy
  refine ⟨η.trans f.symm, s, ?_, ?_, ?_⟩
  · intro a x
    apply f.injective
    change f (H (X.action a).asHom (f.symm (η x))) = f (f.symm (η _))
    rw [show f (H (X.action a).asHom (f.symm (η x))) = H (Y.action a).asHom (f (f.symm (η x)))
      from tateIso_intertwines pt hAway e (he.2 a) _, f.apply_symm_apply, f.apply_symm_apply]
    exact ha a x
  · intro x
    apply f.injective
    change f (H X.frobeniusIso.hom (f.symm (η x))) = f (f.symm (η _))
    rw [show f (H X.frobeniusIso.hom (f.symm (η x))) = H Y.frobeniusIso.hom (f (f.symm (η x)))
      from tateIso_intertwines pt hAway e he.1 _, f.apply_symm_apply, f.apply_symm_apply]
    exact hg x
  · intro w x y
    refine Eq.trans ?_ (hpair w x y)
    apply congrArg (PrimeToFiniteAdeleCoordinates.eval p w)
    apply congrArg s
    exact weilForm_symm (R := Spec (CommRingCat.of (LocalResidueClosure v.1))) pt hAway P
      X.dualWitness compatibility Y.dualWitness e (Y.changeForm (c w)) (hl w) (η x) (η y)

end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
