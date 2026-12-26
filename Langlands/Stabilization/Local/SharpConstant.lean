import Langlands.Stabilization.Local.AuxiliarySum
import Langlands.Stabilization.Spectral.SharpProjection

/-! # Sharp projection and the transferred constant term in MW X.7.4 and X.7.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.SharpConstant

open GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open Sharp TwistedElliptic
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}

/-- Two rational sharp points represented by one geometric point of the Levi. -/
def Related (L : SourceLevi G M) (a : Points G.α) (b : Points M.α) : Prop :=
  ∃ x : Geom M.G, quotient M.α x = b.val ∧
    quotient G.α (M.G.affinePointsTarget (L.L.levi ≫ L.L.incl) _ x) = a.val

/-- The two consequences of the maps from the intermediate central quotient
needed to compare sharp projections at this place. -/
def Lifts (L : SourceLevi G M) {D : Diagram.{0,0,0}} (A : LocalAction G.α D) : Prop :=
  (∀ b, ∃ a, Related L a b) ∧
    ∃ s : A.Representatives, ∀ q, ∃ b, Related L (s.val q) b

/-- The ambient and Levi characters agree on common lifts. -/
def Extends (L : SourceLevi G M) (ξ : Extension G.α G.D.ω) (χ : Extension M.α M.D.ω) : Prop :=
  ∀ a b, Related L a b → ξ.val a = χ.val b

/-- Local sharp action and elliptic transfers in coordinates of the given
invariant orbital quotient. -/
structure System (G : SourceSpace F) where
  D : Diagram.{0,0,0}
  A : LocalAction G.α D
  P : LocalTransfer A G.D.ω
  coord : G.tests.Q ≃ₗ[ℂ] D.source.Q

namespace System

variable (U : System G)

def act (a : Points G.α) : G.tests.Q →ₗ[ℂ] G.tests.Q :=
  U.coord.symm.toLinearMap.comp ((U.A.act a).comp U.coord.toLinearMap)

def project (s : U.A.Representatives) (ξ : Extension G.α G.D.ω) (f : G.tests.Q) : G.tests.Q :=
  U.coord.symm (U.A.project s ξ (U.coord f))

def entry (e : U.D.E) : G.tests.Q →ₗ[ℂ] (U.D.stable (U.D.top e)).Q :=
  (LinearMap.proj e).comp (U.P.T.comp U.coord.toLinearMap)

/-- Identify an auxiliary transfer sum with the evaluation of one elliptic
component in the simultaneous transfer. -/
def Reads {Y : StableSpace F} (B : LocalMatching G Y) (e : U.D.E) : Prop :=
  ∀ p : B.N.rows Y.E, ∃ j : (U.P.m e).regular,
    ∀ y, auxiliaryValue B p y = (U.D.stable (U.D.top e)).eval j.val (U.entry e y)

end System

/-- Conjugation on the two normalized orbital evaluations uses the same
representative and change of measure on a common regular orbit. -/
def Aligned (L : SourceLevi G M) (U : System G) (W : System M) : Prop :=
  ∀ a b, Related L a b → ∀ p : L.L.regular, ∃ (q : L.L.regular) (k : ℂ),
    (∀ f, G.tests.eval (L.L.ambient p) (U.act a f) = k * G.tests.eval (L.L.ambient q) f) ∧
    ∀ y, M.tests.eval p.val (W.act b y) = k * M.tests.eval q.val y

/-- Projection onto the ambient extension of a Levi character preserves the
corresponding transfer of the constant term and kills all other characters. -/
def Statement : Prop :=
  SharpProjectionStatement.{0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    (L : SourceLevi G M) (laws : DescentLaws.{0}) (U : System G) (W : System M),
    Aligned L U W →
    (∀ a b, Related L a b → ∀ f, L.constant laws (U.act a f) = W.act b (L.constant laws f)) ∧
    (Lifts L U.A → ∀ (ξ : Extension G.α G.D.ω) (χ : Extension M.α M.D.ω),
      Extends L ξ χ → ∀ (s : U.A.Representatives) (f : G.tests.Q) (e : W.D.E),
      W.entry e (L.constant laws (U.project s ξ f)) =
        (if W.P.omegaSharp e = χ then W.entry e (L.constant laws f) else 0) ∧
      ∀ {Y : StableSpace F} (B : LocalMatching M Y), W.Reads B e →
        ∀ p : B.N.rows Y.E, auxiliaryValue B p (L.constant laws (U.project s ξ f)) =
          if W.P.omegaSharp e = χ then auxiliaryValue B p (L.constant laws f) else 0)

end Langlands.Stabilization.Local.SharpConstant
