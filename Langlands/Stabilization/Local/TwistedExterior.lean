import Langlands.Stabilization.Local.TwistedLinks

/-! # Compact support and the exterior identity on a twisted Levi -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

section
variable {G Y : Type} [Group G] (B : TwistedSpace G Y)

/-- The opposite group acting by the right conjugations of the given space. -/
def Conjugators (_ : TwistedSpace G Y) := Gᵐᵒᵖ

instance : Group (Conjugators B) := inferInstanceAs (Group Gᵐᵒᵖ)

instance : MulAction (Conjugators B) Y where
  smul g := B.conj (MulOpposite.unop g)
  one_smul y := (B.centralizer y).one_mem
  mul_smul g h y := B.conj_mul (MulOpposite.unop h) (MulOpposite.unop g) y

end

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {C : ComparisonInputs t L} {D : N → LeviChart.{0,0,0}}

/-- A support upstairs is tested on auxiliary functions by projection to
the twisted group downstairs. -/
def StableSupport (Y : StableSpace F) (d : stableGeom Y) (K : Set (rationalPoints Y.H)) : Prop :=
  d.val ∈ onSet (A := Y.tests) (Y.E.testSpace Y.S.χ).subtype Y.E.project K

/-- Input support estimates before ordinary recursion and before summing
the individual compact endoscopic integrals. -/
structure CompactControl (S : LinkData C D) where
  weighted : ∀ g, SupportedOnCompact (Conjugators (rationalTwist M.α))
    (fun p : L.L.regular => {p.val.val}) (fun p f => S.J p g f)
  supp : ∀ i, stableGeom (C.E.levi i).Y → Set (rationalPoints (C.E.levi i).Y.H)
  supported : ∀ i d, StableSupport (C.E.levi i).Y d (supp i d)
  individual : ∀ i, SupportedOnCompact (Conjugators (rationalTwist (C.E.levi i).Y.θ))
    (supp i) (fun d f => S.individual i d f)
  rel : ∀ i, rationalPoints (C.E.levi i).Y.H → rationalPoints M.G → Prop
  lifts : ∀ p : L.L.regular, ∃ d, C.E.transfer d = M.tests.eval p.val ∧
    ∀ i, ∀ y ∈ supp i (d i), rel i y p.val.val
  compact : ∀ i, ∀ K : Set (rationalPoints (C.E.levi i).Y.H), IsCompact K →
    ∃ Ω : Set (rationalPoints M.G), IsCompact Ω ∧
      ∀ y ∈ saturation (Conjugators (rationalTwist (C.E.levi i).Y.θ)) K,
        ∀ x, rel i y x → x ∈ saturation (Conjugators (rationalTwist M.α)) Ω

structure ExteriorLaws : Prop where
  links : TwistedLinksStatement
  src : SourceStabilityLaws.{0}
  ordinary : CompactSystem.LinkStatement.{0,0,0,0}
  endoscopic : LinkExpansion.EndoscopicLinkStatement.{0,0,0,0,0,0,0,0,0,0,0}
  difference : LinkPair.WeightedDifferenceStatement.{0,0,0,0,0,0}
  quotient : OrbitalChart.CompactClassStatement.{0,0,0}
  support : CompactSystem.SupportStatement.{0,0,0,0,0,0}
  transfer : SupportTransferStatement.{0,0,0,0,0,0,0,0,0}

universe z w

def TwistedExteriorStatement : Prop :=
  ExteriorLaws →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {D : N → LeviChart.{0,0,0}} (S : LinkData C D), CompactControl S →
    ∀ {Y : Type z} [TopologicalSpace Y] {Z : Type w} [TopologicalSpace Z]
      (A : Coordinates M Y) (B : Coordinates X Z),
    (∀ f : X.tests.Q, ∃ Ω : Set (rationalPoints M.G), IsCompact Ω ∧
      ∀ p : L.L.regular, p.val.val ∉ saturation (Conjugators (rationalTwist M.α)) Ω →
        S.cI p ⊤ (S.top f) = 0 ∧ S.cIE (M.tests.eval p.val) f = 0) ∧
    Epsilon.Away (chart M) X.tests A.index B.index (exceptional t B.P.value) L.L.regular
      C.invariant.integral (C.E.integral C.stable) (S.ordinaryTheta - S.endoscopicTheta)

end Langlands.Stabilization.Local.Twisted
