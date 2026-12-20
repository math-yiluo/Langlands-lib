import Langlands.Endoscopy.Weighted.UnitParabolic
import Langlands.Endoscopy.Weighted.LeviRegrouping
import Langlands.Endoscopy.Weighted.CentralizerDescent

/-! # Parabolic descent on equisingular orbits by the faces of the weight -/

noncomputable section
open MeasureTheory Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.GMFamily Classical
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped NNReal RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w e

variable {A A' : Tests.{u,v}} {J : Ordinary A} {J' : Ordinary A'}

/-- An orbital integral with the hyperspecial test of `J`. The scale includes
any scalar of the orbital distribution in addition to the discriminant. -/
structure UnitOrbit (J : Ordinary A) where
  [sc : SecondCountableTopology J.G]
  [t2 : T2Space J.G]
  [lc : LocallyCompactSpace J.G]
  p : J.X
  Z : Subgroup J.G
  fixes : Z ≤ J.space.centralizer p
  m : OrbitMeasure J.measure.μ Z
  ω : J.G →* ℂˣ
  unramified : ∀ k ∈ J.measure.K, ω k = 1
  scale : ℂ

namespace UnitOrbit

variable (O : UnitOrbit J)

def density (v : LeftQuotient O.Z → ℂ) (q : LeftQuotient O.Z) : ℂ :=
  weightedOrbit J.space O.p O.fixes O.ω (J.coset.indicator fun _ => 1) q * v q

def value (v : LeftQuotient O.Z → ℂ) : ℂ :=
  O.scale * ∫ q, O.density v q ∂O.m.ν

/-- The equisingular orbital formula on the full space of tests. -/
def Represents (v : LeftQuotient O.Z → ℂ) (γ : Dist A) : Prop :=
  ∃ (_ : TopologicalSpace J.X), J.space.IsTopological ∧
    ∀ f : SchwartzBruhat J.X, J.J J.measure.μ f.val γ = O.scale *
      ∫ q, weightedOrbit J.space O.p O.fixes O.ω f.val q * v q ∂O.m.ν

/-- A face weight on the ambient orbit only depends on the Levi coordinate.
The centralizers and their measures are identified by the Levi embedding. -/
def IsFace (v : LeftQuotient O.Z → ℂ) (N : UnitOrbit J') (w : LeftQuotient N.Z → ℂ) : Prop :=
  ∃ (_ : TopologicalSpace J.X) (_ : TopologicalSpace J'.X) (Q : UnitChart J J')
    (i : N.Z ≃ₜ* O.Z) (a : ℝ≥0),
    O.p = Q.P.j N.p ∧ (∀ z, (i z).val = Q.P.i z.val) ∧ MeasurePreserving i N.m.dh O.m.dh ∧
    N.ω = O.ω.comp Q.P.i.toMonoidHom ∧ Q.P.U ≤ O.ω.ker ∧
    Q.P.Jacobian N.p a ∧ O.scale = N.scale * (Q.P.root N.p : ℂ) * (a : ℂ) ∧
    ∀ m (u : Q.P.U) (k : Q.P.K),
      v (Quotient.mk _ (Q.P.i m * (u.val * k.val))) = w (Quotient.mk _ m)

end UnitOrbit

/-- Weighted Iwasawa integration on one face of the polytope. -/
def FaceIntegralStatement : Prop :=
  ∀ (A A' : Tests.{u,v}) (J : Ordinary A) (J' : Ordinary A')
    (O : UnitOrbit J) (N : UnitOrbit J') (v : LeftQuotient O.Z → ℂ) (w : LeftQuotient N.Z → ℂ),
    O.IsFace v N w → Integrable (O.density v) O.m.ν → O.value v = N.value w

/-- Specialize an orbital formula to the unit in its own Haar coordinates. -/
def OrbitUnitStatement : Prop :=
  ∀ (A : Tests.{u,v}) (J : Ordinary A) (O : UnitOrbit J) (v : LeftQuotient O.Z → ℂ)
    (γ : Dist A), O.Represents v γ → J.r γ = O.value v

variable {ι : Type w} [SemilatticeSup ι] [OrderBot ι] [Fintype ι]
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The heights at `R` are projected from those at `B`. The same root
arrangement parametrizes the full interval from `B` to `H`. -/
structure FaceHeights (D : LeviSpaces ι E) (B H R : ι) (X : Type u) where
  Φ : Finset E
  roots : IsRootSet Φ
  base : IsLeviSpace Φ (D.flat B)
  middle : IsLeviSpace Φ (D.flat R)
  center : centralSpace Φ = D.flat H
  interval : ∀ L, L ∈ leviSpaces Φ (D.flat B) ↔ ∃ T, B ≤ T ∧ T ≤ H ∧ D.flat T = L
  ξ : E
  transverse : IsTransverseOffset Φ (D.flat R) (D.flat B) ξ
  big : X → Finset E → D.flat R
  small : X → Finset E → D.flat B
  positive : ∀ x, IsPositiveOrthogonalSet Φ (D.flat R) (-big x)
  positive' : ∀ x, IsPositiveOrthogonalSet Φ (D.flat B) (-small x)
  projection : ∀ x, HeightsUnder Φ Φ (D.flat R) (D.flat B) (big x) (small x)

namespace FaceHeights
variable {D : LeviSpaces ι E} {B H R : ι} {X : Type u} (Y : FaceHeights D B H R X)

def full (x : X) : ℂ := twistedWeight Y.Φ (D.flat R) (Y.big x)

def face (T : ι) (x : X) : ℂ :=
  let Q := descentSection Y.Φ (D.flat R) (D.flat H) Y.ξ (D.flat T)
  twistedWeight (leviRoots Y.Φ Q) (D.flat B) (fun S => Y.small x (Q ∪ S))

end FaceHeights

/-- The spectral weight with the exact relative measure factors used for
successive descent. -/
def FaceWeightStatement : Prop :=
  ∀ (ι : Type w) [SemilatticeSup ι] [OrderBot ι] [Fintype ι]
    (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : LeviSpaces ι E) (B H R : ι), B ≤ R → R ≤ H → ∀ (X : Type u)
    (Y : FaceHeights D B H R X) (x : X),
    Y.full x = ∑ T, (D.dFrom B H R T : ℂ) * Y.face T x

/-- Upper and lower distributions from a common equisingular orbit. The lower
orbital formulas are required only for nonzero determinants. -/
def orbitRows (D : LeviSpaces ι E) (B H R : ι) (J : Ordinary A) (K : ι → Ordinary A') :
    Set (Dist A × Dist A') :=
  {z | ∃ (O : UnitOrbit J) (Y : FaceHeights D B H R (LeftQuotient O.Z)),
    O.Represents Y.full z.1 ∧ ∀ T, D.dFrom B H R T ≠ 0 →
      Integrable (O.density (Y.face T)) O.m.ν ∧
      ∃ (N : UnitOrbit (K T)) (w : LeftQuotient N.Z → ℂ),
        O.IsFace (Y.face T) N w ∧ N.Represents w z.2}

/-- Descent at the unit for any linear combination of the orbital rows. -/
def OrbitRowStatement : Prop :=
  ∀ (ι : Type w) [SemilatticeSup ι] [OrderBot ι] [Fintype ι]
    (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : LeviSpaces ι E) (B H R : ι), B ≤ R → R ≤ H → ∀ (A A' : Tests.{u,v})
    (J : Ordinary A) (K : ι → Ordinary A') (z : Dist A × Dist A'),
    z ∈ Submodule.span ℂ (orbitRows D B H R J K) →
    J.r z.1 = ∑ T, (D.dFrom B H R T : ℂ) * (K T).r z.2

def ParabolicFacesStatement : Prop :=
  OrbitUnitStatement.{u,v} ∧ FaceIntegralStatement.{u,v} ∧
    FaceWeightStatement.{u,w,e} ∧ OrbitRowStatement.{u,v,w,e}

end Langlands.Endoscopy.Weighted.Unramified
