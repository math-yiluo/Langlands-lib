import Langlands.Endoscopy.Weighted.DiagramCommonMap
import Langlands.Endoscopy.Weighted.SignedModel

/-! # Specializing a signed Weyl model at a diagram -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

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
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

variable (n : R.Index → ℤ) (r : NormRoots X R)

open WeylCup
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y z) [Normal F K]
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction W a.orientation.signs}
  (J : SignedModel L c.coordinates c'.coordinates)

/-- Data on the original torus complexes and the retained rows. -/
structure Placement where
  ha : R.PreservesRestrictions
  hb : q.Follows b a.positive
  hi : q.Isolated b
  i : W →* Λ
  twist : Twist L.ρ L.j i L.α
  act : ∀ w, R.act ((p w).restrictNormal K) = a.act (i w)
  scalar : ∀ w t, Outside.units F Ω (p w) t = δ (i w) t
  g : (restrict p X).Map (restrict i Z)
  f : (restrict i Z').Map (restrict (MonoidHom.id W) Y)
  geom : q.GeometricEvaluations b n r a ha i c g
  dual : q.DualEvaluations b n u a ha i c' f

namespace Placement
variable {q b n r u} (Dg : q.Placement b n r u (L := L) (c := c) (c' := c'))

def forward := q.geomTransport b n r a Dg.i c Dg.g Dg.ha Dg.hb Dg.hi Dg.act Dg.scalar Dg.geom

def backward := q.dualTransport b n u a Dg.i c' Dg.f Dg.ha Dg.hb Dg.hi Dg.act Dg.dual

def geomMap := q.toCommon b n r Dg.i Dg.hi c Dg.forward

def dualMap := q.fromCommon b n Dg.i Dg.hi u c' Dg.backward

/-- The logarithm map must lift the induced parameter map and preserve
both evaluations on the period lattices. -/
structure Logarithms where
  A : Type*
  B : Type*
  [groupA : CommGroup A]
  [groupB : CommGroup B]
  log : TorusComplex W A B
  exp : log.Map (restrict (MonoidHom.id W) (q.fullDual b n u).full)
  h₀ : Function.Surjective exp.f₀
  h₁ : Function.Surjective exp.f₁
  E : TorusLogCup (restrict p (q.fullGeom b n r).full) exp J.N
  adj : TorusLogCup.Adjoint E (WeylCup.evaluation J.E Dg.i (twist_action J.base Dg.twist J.trivial))
    Dg.geomMap Dg.dualMap

attribute [instance] Logarithms.groupA Logarithms.groupB

namespace Logarithms
variable {J Dg} (B₀ : Dg.Logarithms J)

def specialization : J.model.Specialization p (q.fullGeom b n r).full (q.fullDual b n u).full where
  i := Dg.i
  twist := Dg.twist
  A := B₀.A
  B := B₀.B
  log := B₀.log
  exp := B₀.exp
  h₀ := B₀.h₀
  h₁ := B₀.h₁
  E := B₀.E
  geom := Dg.geomMap
  dual := Dg.dualMap
  adj := B₀.adj

variable [CharZero K] [IsTopologicalGroup W] [IsTopologicalGroup U']
  (ε : rationalPoints S.toGrp) (y : (Gal(Ω/F) → U) × V) (d : q.WeilLift p (q.gauges b))

/-- Equations after projection onto the two original complexes. -/
structure Boundaries (Dg : q.Placement b n r u (L := L) (c := c) (c' := c'))
    (J : SignedModel L c.coordinates c'.coordinates) where
  v : M
  v' : U'
  geom₀ : ∀ w, Dg.g.f₀ (y.1 (p w) * b.product (q.fullData b n ε) (p w)) =
    J.geom.x (Dg.i w) * (v⁻¹ * Z.act₀ (Dg.i w) v)
  geom₁ : Dg.g.f₁ y.2 = J.geom.point * Z.d v
  dual₀ : ∀ w, z.1 w / q.rootProduct b (q.supportedDual u) (d.parameter w) *
    q.dualCorrection b n u (b.inversions (p w)) = Dg.f.f₀ (J.dual.x (Dg.i w)) * (v'⁻¹ * Y.act₀ w v')
  dual₁ : z.2 = Dg.f.f₁ J.dual.point * Y.d v'

variable {ε y d}
  (hY : ∀ f, Y.regular f ↔ Continuous f) (hc : Continuous p) (hz : Y.IsCycle z)
  (hn : ∀ i ∈ q.support, Odd (n i)) (hs : q.AllSigns ε) (hy : X.IsCycle y)
  (hl : IsLocallyConstant y.1) (hv : r.HasValues ε y.2)
  (h : Boundaries ε y d Dg J)

include hY hc hz hn hs hy hl hv h in
def represents : B₀.specialization.Represents (q.fullPoint b n r ε y)
    (q.fullParameter b n u d.parameter) where
  u := (h.v,1)
  v := ((h.v',1),1)
  geom := q.toCommon_boundary b n r Dg.i Dg.hi c Dg.forward ε hz hs hy hl hv
    J.geom.cycle rfl h.v h.geom₀ h.geom₁
  dual := q.fromCommon_boundary b n Dg.i Dg.hi u c' Dg.backward hY d hc hz hn
    J.dual.cycle rfl h.v' h.dual₀ h.dual₁

include hY hc hz hn hs hy hl hv h in
theorem pair_eq : B₀.specialization.pairing.pair (q.fullPoint b n r ε y)
    (q.fullParameter b n u d.parameter) = J.model.reference :=
  B₀.specialization.pair_eq (B₀.represents hY hc hz hn hs hy hl hv h)
    (q.fullPoint_cycle b n r ε hz hs hy hl hv) (q.fullParameter_cycle b n u hY d hc hz hn)

end Logarithms
end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
