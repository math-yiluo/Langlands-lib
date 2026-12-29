import Langlands.Endoscopy.Weighted.LeviWallReduction
import Langlands.Endoscopy.Weighted.SignedContinuousReference
import Langlands.Endoscopy.Weighted.ContinuousPointLift

/-! # Continuous local invariant of a pinned relative factor -/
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
  (E : MatchedPinning R) [MulDistribMulAction E.W (SeparableClosure F)ˣ]

local notation "Ω" => SeparableClosure F
local notation "Γ" => Gal(SeparableClosure F/F)

/-- Wall representatives and a duality on extendible inputs. The zero
index on the ordinary cohomology model is unused in the evaluation. -/
structure ArithmeticPinning where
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
  [coeff : MulDistribMulAction Λ Ωˣ]
  Z₂ : TorusComplex Λ A₂ B₂
  p₂ : Z₂.Map Z'
  b₂ : Λ →* MulAut F₂
  t₂ : a.orientation.signs.Coordinates b₂ Z₂
  w₂ : F₂ →* ℂˣ
  e₂ : Exponential t₂ c'.coordinates p₂ w₂
  E₂ : TorusLogCup Z p₂ Ωˣ
  χ₂ : w₂.ker →* Ωˣ →* Ωˣ
  cup : ReferenceCup e₂ E₂ c χ₂
  base : ∀ g (n : Ωˣ), L.j g • n = g • n
  fixed : ∀ k (n : Ωˣ), L.ρ k • n = n

  tori : Direction.PairTori (D := R.D) («Ω» := Ω) E₂ w₂
  walls : tori.FirstWalls based t₂ x z
  I : Type
  [finite : Fintype I]
  geom : x.word.Sections R.D.I R.G.I
  dual : z.word.Sections R.D.I I
  reps : walls.Representatives geom dual
  log : place.Logarithms.{0,0} (reps.signed values cup field 0 base fixed)

  weil : IsWeilProjection p
  action : ∀ (w : E.W) (a : Ωˣ), Units.map (p w).toMonoidHom a = w • a
  orbits : L.ScalarOrbits p δ (1 : Λ →* MulAut ℂˣ) b₂
  tw : ExtendsLocally p place.twist.w
  raw : LocalLogs p (restrict L.j Z) (exponential L.j p₂)
    (pull L.j (x.word.y,x.v)) (pull L.j (z.word.y,z.v))
  geo₀ : ∀ a, IsLocallyConstant (fun σ => (R.q.fullGeom b R.R.powers r).full.act₀ σ a)
  geo₁ : ∀ a, IsLocallyConstant (fun σ => (R.q.fullGeom b R.R.powers r).full.act₁ σ a)
  log₀ : ∀ a, ExtendsLocally p (fun g => log.log.act₀ g a)
  log₁ : ∀ a, ExtendsLocally p (fun g => log.log.act₁ g a)
  inner : R.q.ReductionPairing b R.R.powers (R.q.onSupport r) (R.q.supportedDual u) dualRegular d
  middle : (R.q.fullGeom b R.R.powers r).point.Pairing (R.q.fullDual b R.R.powers u).cochain
  forget : TorusComplex.Natural (R.q.fullGeom b R.R.powers r).forgetPoint
    (R.q.fullDual b R.R.powers u).includeCochain middle inner.full
  extend : (R.q.fullGeom b R.R.powers r).FiniteNatural weil action (R.q.fullDual b R.R.powers u)
    log.E log.h₀ log.h₁ middle

namespace ArithmeticPinning
variable {E} (D : E.ArithmeticPinning)

/-- The original restricted cycles, before any inversion factors. -/
def pair : WordPair.{0,0,0,0,0,0,0,0,0,0} E.W Ωˣ 0 := by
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

/-- The scalar is computed in continuous Galois cohomology. -/
def scalar : ℂˣ := D.pair.arithmeticScalar D.weil D.action D.raw

theorem relative : E.relative = ((D.scalar)⁻¹ : ℂˣ) := by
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
  have H : D.place.PinnedData (D.reps.signed D.values D.cup D.field 0 D.base D.fixed)
      R.m.ε D.d E.t E.p E.χ E.i D.A₁ D.π₂ :=
    D.x.pinned D.z D.based D.walls.lifts D.values D.field _ _ _ _ _ _ _ D.d D.expansion
      D.adapted D.special D.lie
  let J := D.reps.signed D.values D.cup D.field 0 D.base D.fixed
  let hR := H.represents D.log D.dualRegular D.continuous D.signs D.lc
  have hl := E.t.relative_lc E.i.j E.p.inverse E.p.inverse_lc D.lc
  have hy := E.t.relative_cycle E.i.j E.p.inverse E.p.inverse_lc (D.regular _ hl)
  have hv : D.r.HasValues R.m.ε (E.t.relative E.i.j E.p.inverse).2 := by
    change D.r.HasValues R.m.ε (E.t.ν * 1)
    rw [mul_one]
    exact D.values
  have hn : ∀ j ∈ R.q.support, Odd (R.R.powers j) := fun j _ => R.R.powers_odd j
  have hx := R.q.inner_cycle D.b R.R.powers D.r R.m.ε E.Z.cycle D.signs hy hl hv
  have hz := R.q.reducedParameter_cycle D.b R.R.powers (R.q.supportedDual D.u) D.dualRegular D.d
    D.continuous E.Z.cycle hn
  have H₁ := R.q.fullPoint_cycle D.b R.R.powers D.r R.m.ε E.Z.cycle D.signs hy hl hv
  have H₂ := R.q.fullParameter_cycle D.b R.R.powers D.u D.dualRegular D.d D.continuous E.Z.cycle hn
  let f₀ := fun j => ((D.place.rows R.m.ε j).argument : Ωˣ → Ωˣ)
  let f := fun j => (WeilInversion.argument (D.place.rows R.m.ε j).multiple : ℂˣ → ℂˣ)
  have hExt := D.orbits.full D.x.v f₀ D.x.word.y D.z.v f D.z.word.y D.raw D.c.coordinates D.e₂
  have di := hExt.twist D.place.twist D.tw J.geom.cycle J.dual.cycle
  have hd : ∀ a, ExtendsLocally D.p (fun g =>
      (R.q.fullDual D.b R.R.powers D.u).full.act₀ g a) := by
    intro a
    obtain ⟨b,rfl⟩ := D.log.h₀ a
    have he := (D.log₀ b).comp D.log.exp.f₀
    simp only [TorusComplex.Map.eq₀] at he
    exact he
  have hFull : LocalLogs D.p (restrict D.p (R.q.fullGeom D.b R.R.powers D.r).full) D.log.exp
      (pull D.p (R.q.fullPoint D.b R.R.powers D.r R.m.ε (E.t.relative E.i.j E.p.inverse)))
      (pull (MonoidHom.id E.W) (R.q.fullParameter D.b R.R.powers D.u D.d.parameter)) := by
    refine ⟨?_,?_,fun a => ⟨_,D.geo₀ a,fun _ => rfl⟩,fun a => ⟨_,D.geo₁ a,fun _ => rfl⟩,
      hd,D.log₀,D.log₁⟩
    · have h := hl.mul (R.q.product_lc D.b (R.q.fullData D.b R.R.powers R.m.ε))
      exact ⟨_,(h.comp₂ hx.1.2 Prod.mk).comp₂ H₁.1.2 Prod.mk,fun _ => rfl⟩
    · rw [hR.dual]
      exact di.second.comp₂ (hd hR.v) (fun a b => D.place.dualMap.f₀ a * (hR.v⁻¹ * b))
  have he := TorusEnlargement.PointLift.continuous_pair_of_eq D.weil D.action D.log.E
    D.log.h₀ D.log.h₁ D.middle D.inner.full
    (R.q.geomLift D.b R.R.powers D.r R.m.ε E.Z.cycle D.signs hy hl hv)
    (R.q.dualLift D.b R.R.powers D.u D.dualRegular D.d D.continuous E.Z.cycle hn)
    D.forget D.extend hx hz H₁ H₂ (R.q.geomLift_eq _ _ _ _ _ _ _ _ _)
    (R.q.dualLift_eq _ _ _ _ _ _ _ _) hFull
  have hm := ExtendsAlong.placement D.weil.dense D.action (cycle D.p H₁) (cycle (MonoidHom.id E.W) H₂)
    D.log.E D.log.h₀ D.log.h₁ J.E J.h₀ J.h₁ J.geom.cycle J.dual.cycle D.base hExt D.place.twist
    D.fixed D.L.cs D.L.simple J.test D.tw hFull D.place.geomMap D.place.dualMap D.log.adj
    hR.u hR.v hR.geom hR.dual
  have hr := D.orbits.reference D.x.v f₀ D.x.word.y D.z.v f D.z.word.y D.raw D.cup.duality
    D.base D.weil.dense D.action D.cup.surj₀ D.cup.surj₁ D.cup.scalar J.geom.cycle J.dual.cycle
  have hs := he.trans (congrArg (fun a => (localPhase F a).toMul) (hm.trans hr))
  exact (D.inner.relativeConstant R.m.ε E.t E.Z E.p E.i.j D.continuous hn D.signs.restrict
    D.lc (R.q.onSupport_values D.r R.m.ε E.t.ν D.values) R.asymmetric).trans
      (congrArg (fun a : ℂˣ => ((a⁻¹ : ℂˣ) : ℂ)) hs)

/-- It suffices to test a translated reference in the same transport class. -/
theorem relative_one {W : Type} [Group W] [MulDistribMulAction W (SeparableClosure F)ˣ]
    {q : W →* Γ} (d : IsWeilProjection q)
    (ha : ∀ (w : W) (a : Ωˣ), Units.map (q w).toMonoidHom a = w • a)
    {ι₂ : H2 (Rep.ofMulDistribMulAction W Ωˣ) →+ Additive ℂˣ} {T : WordPair W Ωˣ ι₂}
    (s : LocalLogs q T.X T.p T.x T.z) (m : WordPair.OverGalois D.p q D.pair T) (a : T.U)
    (h : T.X.regular (T.x * T.X.boundary a).1) (u : (T.translate a h).Unramified)
    (he : u.degree = d.degree) (hu : (T.translate a h).IntegralAt d.φ) :
    E.relative = 1 := by
  have hs : D.scalar = 1 :=
    m.scalar_one D.weil d D.action ha D.raw s a h u he hu
  rw [D.relative,hs,inv_one,Units.val_one]

end ArithmeticPinning
end Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
