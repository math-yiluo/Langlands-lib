import Langlands.Endoscopy.Weighted.DiagramFirstWalls
import Langlands.Endoscopy.Weighted.LeviPinnedReduction
import Langlands.Endoscopy.Weighted.ReferencePairTransport

/-! # Absolute wall representatives on the covering Levi -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory groupCohomology
open WeylCup RootSigns DiagramTransferRoots DiagramTransferRoots.Placement

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {R : MatchedRoots F} [Normal F R.K] [Algebra R.K (SeparableClosure F)]
  [IsScalarTower F R.K (SeparableClosure F)] [Fintype R.D.I] [Fintype R.G.I]
  (E : MatchedPinning R) {M₂ : Type} [CommGroup M₂] [MulDistribMulAction E.W M₂]
  (ι₂ : H2 (Rep.ofMulDistribMulAction E.W M₂) →+ Additive ℂˣ)

local notation "Ω" => SeparableClosure F
local notation "Γ" => Gal(SeparableClosure F/F)

/-- Root product at the projected Lie point on the covering Levi. -/
def leviRootTerm (B : MatchedRoots F) : ℂˣ :=
  Units.mk0 (B.q.lieDeltaII (B.C.lieImage B.m.barred) (B.m.fields B.q B.h))
    (B.q.lieDeltaII_ne_zero_of_symmetric (B.m.fields B.q B.h) (by
      intro j hj
      obtain ⟨k,rfl⟩ := B.c.symmetric j hj
      rw [DiagramAmbient.lieImage,← B.c.root_value]
      exact B.m.cover_regular_of_levi B.c k))

/-- Lifted pinning words and a common logarithmic comparison. The
simple generators are specified by roots of the first group. -/
structure WallPinning where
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
  x : place.GeometricWords R.m.ε E.t E.p E.χ (L₀ := leviRootTerm R) E.i A₁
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

  tori : Direction.PairTori (D := R.D) («Ω» := Ω) E₂ w₂
  walls : tori.FirstWalls based t₂ x z
  I : Type
  [finite : Fintype I]
  geom : x.word.Sections R.D.I R.G.I
  dual : z.word.Sections R.D.I I
  reps : walls.Representatives geom dual
  log : place.Logarithms.{0,0} (reps.signed values cup field ι₂ base fixed)
  pairings : place.Pairings (reps.signed values cup field ι₂ base fixed) d log dualRegular

namespace WallPinning
variable {E ι₂} (D : E.WallPinning ι₂)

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
  let := D.finite
  exact {
    U := D.M, V := D.N, R := D.M', S := D.N', A := D.A₂, B := D.B₂
    X := restrict D.L.j D.Z, Y := restrict D.L.j D.Z', L := restrict D.L.j D.Z₂
    p := exponential D.L.j D.p₂, h₀ := D.cup.surj₀, h₁ := D.cup.surj₁
    E := evaluation D.E₂ D.L.j D.base
    x := pull D.L.j (D.x.word.y,D.x.v), z := pull D.L.j (D.z.word.y,D.z.v)
    hx := D.L.raw_cycle D.c.coordinates D.x.v (fun j => (D.place.rows R.m.ε j).argument)
      D.x.word.y (D.x.input D.z D.based D.walls.lifts D.values D.field).cycle
    hz := D.L.raw_cycle D.c'.coordinates D.z.v
      (fun j => WeilInversion.argument (D.place.rows R.m.ε j).multiple)
      D.z.word.y (D.z.input D.x D.based D.walls.lifts D.values D.field).cycle
    geom := D.x.word.geometricFrame D.x.y D.x.places
    dual := D.z.word.frame D.π₂ D.z.ad D.z.θ D.z.s₀ D.inj D.comm D.diff D.z.point }

/-- Use the same chamber sections to realize the two enlarged cycles. -/
def realization : E.Realization := by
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
  let := D.finite
  have H : D.place.PinnedData (D.reps.signed D.values D.cup D.field ι₂ D.base D.fixed)
      R.m.ε D.d E.t E.p E.χ E.i D.A₁ D.π₂ :=
    D.x.pinned D.z D.based D.walls.lifts D.values D.field _ _ _ _ _ _ _ D.d D.expansion
      D.adapted D.special D.lie
  exact pinnedRealization H D.pairings D.continuous D.signs D.lc

theorem reference : D.realization.model.reference = D.pair.scalar := by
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
  let := D.finite
  exact D.cup.raw D.based D.walls.lifts D.values D.field ι₂ D.base D.fixed
    (D.reps.blocks D.values D.cup D.field)

theorem relative : E.relative = ((D.pair.scalar)⁻¹ : ℂˣ) := by
  rw [D.realization.relative,D.reference]

variable {R₀ : MatchedRoots F} [Normal F R₀.K] [Algebra R₀.K (SeparableClosure F)]
  [IsScalarTower F R₀.K (SeparableClosure F)] [Fintype R₀.D.I] [Fintype R₀.G.I]
  {E₀ : MatchedPinning R₀} [MulDistribMulAction E₀.W M₂]
  {ι₀ : H2 (Rep.ofMulDistribMulAction E₀.W M₂) →+ Additive ℂˣ}
  (D₀ : E₀.WallPinning ι₀) (h : D.pair.Comparison D₀.pair)

include h in
theorem compare : E.relative = E₀.relative := by
  rw [D.relative,D₀.relative,h.scalar_eq]

include h in
theorem normalized (d : E₀.UnramifiedData) : E.relative = 1 :=
  (D.compare D₀ h).trans d.relative_one

end WallPinning
end Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
