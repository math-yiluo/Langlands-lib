import Langlands.Endoscopy.Weighted.DiagramPairPeriods
import Langlands.Endoscopy.Weighted.DiagramPairRepresentatives
import Langlands.Endoscopy.Weighted.RowReflectionTest

/-! # Absolute tori for the two exceptional reflection tests -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W : Type} {U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p}
  {H₀ H₁ : Type*} [Group H₀] [Group H₁] [MulDistribMulAction W H₀] [MulDistribMulAction W H₁]
  {ρ : H₀ →* H₁} {Z₀ : WeilTorus Y ρ}
  (b : R.CorootSystem hp reg Q q.s Z₀.representative)

variable (r : NormRoots X R)

open WeylCup
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y Z₀.representative) [Normal F K]
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction W a.orientation.signs}
namespace Placement
variable {q b r u} (Dg : q.Placement b R.powers r u (L := L) (c := c) (c' := c'))
  [CharZero Ω] (ε : rationalPoints S.toGrp)
  {J J' Y' : Type*} [Group J] [Group J'] [MulDistribMulAction Gal(Ω/F) J]
  [MulAction Gal(Ω/F) Y'] {B₀ : TwistedSpace J' Y'} {π : J →* J'} (t : PinnedTorus X B₀ π)
  {S₀ Y₀ A₀ : Type*} [Group S₀] [MulDistribMulAction Gal(Ω/F) S₀]
  [MulAction Gal(Ω/F) Y₀] [MulAction S₀ Y₀] [SMulDistribClass Gal(Ω/F) S₀ Y₀]
  {x₀ : MulAction.fixedPoints Gal(Ω/F) Y₀} [CommGroup A₀] [MulDistribMulAction Gal(Ω/F) A₀]
  (l : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 Gal(Ω/F) A₀ →* ℂˣ) {L₀ : ℂˣ}
  (i : OrbitEmbedding (l.orbit χ L₀) t)
  {J₁ J₂ Y₁ : Type*} [Group J₁] [Group J₂] [MulDistribMulAction Λ J₁]
  {B₁ : TwistedSpace J₂ Y₁} {π₁ : J₁ →* J₂} {T₁ : TwistedCoordinates Z B₁ π₁}
  (A₁ : Normalizers T₁) {J₃ J₄ : Type*} [Group J₃] [Group J₄] [MulDistribMulAction Λ J₃]
  (π₂ : J₃ →* J₄)


variable {Dg ε t l χ i A₁ π₂}
  (x : Dg.GeometricWords ε t l χ i A₁) (z : Dg.DualWords ε π₂)

open SignedAction.Words RootSigns Adjacent

variable {A₂ B₂ : Type*} {F₂ : Type} {M₂ : Type} [CommGroup A₂] [CommGroup B₂] [CommGroup F₂] [CommGroup M₂]
  [MulDistribMulAction Λ M₂] {Z₂ : TorusComplex Λ A₂ B₂} {p₂ : Z₂.Map Z'}
  {b₂ : Λ →* MulAut F₂} {t₂ : a.orientation.signs.Coordinates b₂ Z₂} {w₂ : F₂ →* ℂˣ}
  {e₂ : Exponential t₂ c'.coordinates p₂ w₂} {E₂ : TorusLogCup Z p₂ M₂}
  {χ₂ : w₂.ker →* Ωˣ →* M₂}

open DiagramAmbient WeylCup.AbsoluteTorus.ScalarMap
namespace Direction

/-- Absolute lattice coordinates and a common evaluation on periods. -/
structure PairTori (E₂ : TorusLogCup Z p₂ M₂) (w₂ : F₂ →* ℂˣ) where
  geo : AbsoluteTorus D.datum Z Ωˣ
  logs : AbsoluteTorus D.datum.flip Z₂ F₂
  duals : AbsoluteTorus D.datum.flip Z' ℂˣ
  g : geo.Cover
  l : logs.Cover
  u : duals.Cover
  ex : logs.ScalarMap duals p₂ w₂
  χ₀ : w₂.ker →* Ωˣ →* M₂
  ev : ex.Periods geo E₂ χ₀

namespace PairTori

def powers (I J : Type) [CommGroup J] (n : ℤ) : J →* (I → J) where
  toFun x _ := x ^ n
  map_one' := by funext k; exact one_zpow n
  map_mul' := by intro x y; funext k; exact mul_zpow x y n

theorem powers_comm (I : Type) (n : ℤ) (w : F₂ →* ℂˣ) (y : F₂) :
    Exponential.aux I w (powers I F₂ n y) = powers I ℂˣ n (w y) := by
  funext k
  exact map_zpow w y n

variable {x z} {h : Λ} (d : Direction x z h) [Fintype D.I]
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  (A₃ : PairTori (D := D) (Ω := Ω) E₂ w₂)
  (b₃ : C.WallPairs d.index.val) (w : a.AdjacentChamber h d.index) (hw : d.chamber = w.signs)
  (ha : A₃.logs.Acts h (C.wallReflection hb d.index.val).val.coweightEquiv
    (C.wallReflection hb d.index.val).val.weightEquiv) (hs : ∀ t, b₂ h t = t)

/-- The positive geometric row uses the highest coroot and the negative
 dual row uses a logarithmic lift of its power diagonal. -/
def period (n : ℤ)
    (hg : ∀ t, c.coordinates.coroot d.index t = A₃.geo.eval (C.corootNorm d.index.val)
      (t ^ PinnedArgument.exponent (Dg.rows ε d.index).multiple))
    (hl : ∀ t, t₂.coroot d.index t = A₃.logs.eval (C.rootNorm d.index.val) (t ^ n))
    (pos : PositiveBlock.{0,_,_,_,0,0,0,_,_} d.geom h d.index ((b₃.geometric hb).sc A₃.g)
      ((b₃.geometric hb).ad A₃.g) ((Dg.rows ε d.index).coefficient Ω))
    (neg : NegativeBlock d.dual h d.index ((b₃.dual hb).sc A₃.u)
      (powers (C.highestLifts d.index.val) ℂˣ n)) : PeriodData d t₂ E₂ w₂ where
  O := C.highestLifts d.index.val
  geo₀ := (b₃.geometric hb).sc A₃.g
  geo₁ := (b₃.geometric hb).ad A₃.g
  log₀ := (b₃.dual hb).sc A₃.l
  dual₀ := (b₃.dual hb).sc A₃.u
  diag := powers _ _ n
  lift := powers _ _ n
  positive := pos
  coroot t := by
    simp only [Coordinates.reorient,hw]
    rw [w.unchanged,ite_eq_right Bool.false_ne_true,(b₃.geometric hb).highest A₃.g,
      AbsoluteTorus.constant,← (C.highest_norms hb d.index.val).2,hg]
  negative := neg
  action := by
    rw [hw]
    apply (b₃.dual hb).corner w A₃.l t₂ ha hs (b₃.reflect_root hb)
    intro t
    rw [hl, (C.highest_norms hb d.index.val).1]
    exact (A₃.logs.constant _ (t ^ n)).symm
  maps := A₃.ex.sc A₃.l A₃.u (b₃.dual hb)
  comm := powers_comm _ n w₂
  α y := tupleCharacter A₃.χ₀ (powers _ _ n y.val)
  eval := A₃.ev.corner b₃ hb A₃.l A₃.g _ _ (powers_comm _ n w₂)

/-- In the opposite sign case the logarithmic slice is controlled by
 the character of the full norm, and both legs use the same pairing. -/
def cube (hτ : A₃.logs.τ = T.θ.indexEquiv ∨ A₃.logs.τ = T.θ.indexEquiv.symm)
    (ht : WallPairs.InDatum.Pulls a A₃.logs b₂) (f : F₂ →* F₂)
    (hc : ∀ v, t₂.root d.index v = f (A₃.logs.ad v (Multiplicative.ofAdd (C.corootNorm d.index.val))))
    (diag : Ωˣ →* (C.highestLifts d.index.val → Ωˣ)) (scale : ℂˣ)
    (square : scale ^ 2 = FoldedLift.twoUnit ℂ)
    (neg : NegativeBlock d.geom h d.index ((b₃.geometric hb).sc A₃.g) diag)
    (pos : PositiveBlock.{0,_,_,_,0,0,0,_,_} d.dual h d.index ((b₃.dual hb).sc A₃.u)
      ((b₃.dual hb).ad A₃.u) scale) : CubeData d t₂ E₂ w₂ where
  O := C.highestLifts d.index.val
  geo₀ := (b₃.geometric hb).sc A₃.g
  log₀ := (b₃.dual hb).sc A₃.l
  log₁ := (b₃.dual hb).ad A₃.l
  dual₀ := (b₃.dual hb).sc A₃.u
  dual₁ := (b₃.dual hb).ad A₃.u
  diag := diag
  scale := scale
  square := square
  negative := neg
  positive := pos
  action := by
    rw [hw]
    exact (b₃.dual hb).slice_of_norm hb w A₃.l t₂ ha (C.wall_coweight hb d.index.val)
      (C.wall_weight hb d.index.val) hτ ht hs f hc
  maps₀ := A₃.ex.sc A₃.l A₃.u (b₃.dual hb)
  maps₁ := A₃.ex.ad A₃.l A₃.u (b₃.dual hb)
  ψ := tupleCharacter A₃.χ₀
  one := tupleCharacter_one _
  first := A₃.ev.first b₃ hb A₃.l A₃.g
  second := A₃.ev.second b₃ hb A₃.l A₃.g

end PairTori
end Direction
end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
