import Langlands.Endoscopy.Weighted.ReferencePairTransport
import Langlands.Endoscopy.Weighted.UnramifiedPinning

/-! # Reduction for matched pinnings via the original words -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted.MatchedPinning
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory groupCohomology
open WeylCup RootSigns DiagramTransferRoots DiagramTransferRoots.Placement

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {R : MatchedRoots F} [Normal F R.K] [Algebra R.K (SeparableClosure F)]
  [IsScalarTower F R.K (SeparableClosure F)] [Fintype R.D.I]
  (E : MatchedPinning R) {M₂ : Type} [CommGroup M₂] [MulDistribMulAction E.W M₂]
  (ι₂ : H2 (Rep.ofMulDistribMulAction E.W M₂) →+ Additive ℂˣ)

local notation "Ω" => SeparableClosure F
local notation "Γ" => Gal(SeparableClosure F/F)

/-- The root product alone, before the Lie splitting character. -/
def rootTerm (B : MatchedRoots F) : ℂˣ :=
  Units.mk0 (B.q.lieDeltaII (B.C.lieImage B.m.barred) (B.m.fields B.q B.h))
    (B.q.lieDeltaII_ne_zero (B.m.fields B.q B.h) ((B.c.regular_iff _).mp (B.m.cover_regular B.c)))

/-- Present the two pairs of words for a matched pinning, together with the
period evaluations, the placed reflection blocks and the transport to the
original group and Lie cochains. -/
structure WordData where
  [dualTop : TopologicalSpace E.U']
  [dualGroup : IsTopologicalGroup E.U']
  [weilGroup : IsTopologicalGroup E.W]
  p : E.W →* Γ
  dense : DenseRange p
  continuous : Continuous p
  regular : ∀ f : Γ → E.U, IsLocallyConstant f → E.C.regular f
  dualRegular : ∀ f, E.D.regular f ↔ Continuous f
  b : R.R.CorootSystem dense regular E.Q R.q.s E.Z.representative
  r : NormRoots E.C R.R
  u : R.q.DualNormRoots p E.D E.Z.representative
  d : R.q.WeilLift p (R.q.gauges b)
  signs : R.q.AllSigns R.m.ε
  lc : IsLocallyConstant E.t.v
  values : r.HasValues R.m.ε E.t.ν
  adapted : R.q.AdaptedData R.m.ε
  special : E.t.r = b.special R.q.a
  lie : ∀ σ, E.i.incl (E.p.r σ).val = E.t.sc (b.product (R.q.lieData b R.m.ε) σ)
  Λ : Type
  [grp : Group Λ]
  a : DiagramRootSymmetry R.C Λ
  based : R.T.θ.indexEquiv '' R.D.simple = R.D.simple
  lifts : a.Lifts
  M : Type
  N : Type
  M' : Type
  N' : Type
  [gM : CommGroup M]
  [gN : CommGroup N]
  [gM' : CommGroup M']
  [gN' : CommGroup N']
  Z : TorusComplex Λ M N
  Z' : TorusComplex Λ M' N'
  δ : Λ →* MulAut Ωˣ
  field : ∀ h, ∃ σ : Ω →+* Ω, ∀ t, (δ h t : Ω) = σ t
  c : a.orientation.Evaluation δ Z
  c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'
  L : SignedAction.{0,0,0} E.W a.orientation.signs
  place : R.q.Placement b R.R.powers r u (L := L) (c := c) (c' := c')
  J₁ : Type
  J₂ : Type
  Y₁ : Type
  J₃ : Type
  J₄ : Type
  [g₁ : Group J₁]
  [g₂ : Group J₂]
  [g₃ : Group J₃]
  [g₄ : Group J₄]
  [act₁ : MulDistribMulAction Λ J₁]
  [act₃ : MulDistribMulAction Λ J₃]
  B₁ : TwistedSpace J₂ Y₁
  π₁ : J₁ →* J₂
  T₁ : TwistedCoordinates Z B₁ π₁
  A₁ : Normalizers T₁
  π₂ : J₃ →* J₄
  x : place.GeometricWords R.m.ε E.t E.p E.χ (L₀ := rootTerm R) E.i A₁
  z : place.DualWords R.m.ε π₂
  expansion : WeilExpansion (b := b) (u := u) z.words d
  inj : Function.Injective z.ad
  comm : ∀ v a, z.ad v * π₂ (z.j a) = π₂ (z.j a) * z.ad v
  diff : ∀ a, z.ad (Z'.d a) = π₂ (z.j a) * (z.θ (π₂ (z.j a)))⁻¹
  A₂ : Type
  B₂ : Type
  F₂ : Type
  [gA : CommGroup A₂]
  [gB : CommGroup B₂]
  [gF : CommGroup F₂]
  [coeff : MulDistribMulAction Λ M₂]
  Z₂ : TorusComplex Λ A₂ B₂
  p₂ : Z₂.Map Z'
  b₂ : Λ →* MulAut F₂
  t₂ : a.orientation.signs.Coordinates b₂ Z₂
  w₂ : F₂ →* ℂˣ
  e₂ : Exponential t₂ c'.coordinates p₂ w₂
  E₂ : TorusLogCup Z p₂ M₂
  χ₂ : w₂.ker →* Ωˣ →* M₂
  cup : ReferenceCup e₂ E₂ c χ₂
  base : ∀ g (n : M₂), L.j g • n = g • n
  fixed : ∀ k (n : M₂), L.ρ k • n = n
  blocks : ∀ k, ∃ h : Direction x z (L.ρ (L.cs.simple k)), Blocks h t₂ E₂ w₂
  log : place.Logarithms.{0,0} (cup.signed based lifts values field ι₂ base fixed blocks)
  pairings : place.Pairings (cup.signed based lifts values field ι₂ base fixed blocks)
    d log dualRegular

namespace WordData
variable {E ι₂} (D : E.WordData ι₂)

/-- The original restricted cycles, before any inversion factors. -/
def pair : WordPair.{0,0,0,0,0,0,0,0,0,0} E.W M₂ ι₂ := by
  let := D.dualTop
  let := D.dualGroup
  let := D.weilGroup
  let := D.grp
  let := D.gM
  let := D.gN
  let := D.gM'
  let := D.gN'
  let := D.g₁
  let := D.g₂
  let := D.g₃
  let := D.g₄
  let := D.act₁
  let := D.act₃
  let := D.gA
  let := D.gB
  let := D.gF
  let := D.coeff
  exact {
    U := D.M, V := D.N, R := D.M', S := D.N', A := D.A₂, B := D.B₂
    X := restrict D.L.j D.Z, Y := restrict D.L.j D.Z', L := restrict D.L.j D.Z₂
    p := exponential D.L.j D.p₂, h₀ := D.cup.surj₀, h₁ := D.cup.surj₁
    E := evaluation D.E₂ D.L.j D.base
    x := pull D.L.j (D.x.word.y,D.x.v), z := pull D.L.j (D.z.word.y,D.z.v)
    hx := D.L.raw_cycle D.c.coordinates D.x.v (fun j => (D.place.rows R.m.ε j).argument)
      D.x.word.y (D.x.input D.z D.based D.lifts D.values D.field).cycle
    hz := D.L.raw_cycle D.c'.coordinates D.z.v
      (fun j => WeilInversion.argument (D.place.rows R.m.ε j).multiple)
      D.z.word.y (D.z.input D.x D.based D.lifts D.values D.field).cycle
    geom := D.x.word.geometricFrame D.x.y D.x.places
    dual := D.z.word.frame D.π₂ D.z.ad D.z.θ D.z.s₀ D.inj D.comm D.diff D.z.point }

theorem relative : E.relative = ((D.pair.scalar)⁻¹ : ℂˣ) := by
  let := D.dualTop
  let := D.dualGroup
  let := D.weilGroup
  let := D.grp
  let := D.gM
  let := D.gN
  let := D.gM'
  let := D.gN'
  let := D.g₁
  let := D.g₂
  let := D.g₃
  let := D.g₄
  let := D.act₁
  let := D.act₃
  let := D.gA
  let := D.gB
  let := D.gF
  let := D.coeff
  exact D.cup.relative_raw D.based D.lifts D.values D.field ι₂ D.base D.fixed D.blocks
    D.d D.expansion D.adapted D.special D.lie D.pairings D.continuous D.signs D.lc R.asymmetric

variable {R₀ : MatchedRoots F} [Normal F R₀.K] [Algebra R₀.K (SeparableClosure F)]
  [IsScalarTower F R₀.K (SeparableClosure F)] [Fintype R₀.D.I]
  {E₀ : MatchedPinning R₀} [MulDistribMulAction E₀.W M₂]
  {ι₀ : H2 (Rep.ofMulDistribMulAction E₀.W M₂) →+ Additive ℂˣ}
  (D₀ : E₀.WordData ι₀) (h : D.pair.Comparison D₀.pair)

include h in
theorem compare : E.relative = E₀.relative := by
  rw [D.relative, D₀.relative, h.scalar_eq]

include h in
theorem normalized (d : E₀.UnramifiedData) : E.relative = 1 :=
  (D.compare D₀ h).trans d.relative_one

end WordData
end Langlands.Endoscopy.Weighted.MatchedPinning
