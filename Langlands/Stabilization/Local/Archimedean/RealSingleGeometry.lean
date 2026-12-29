import Langlands.Stabilization.Local.Archimedean.RealFirstComparison
import Langlands.Stabilization.Local.Archimedean.RealComponentSupport

/-! # Compactness and the two identities at one real Levi datum (MW IX.7.5) -/

noncomputable section
open Classical Finset Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

namespace Langlands.Stabilization.Local.Archimedean
open CompactSystem Weighted

universe w r k l p z x b y

/-- A single elliptic datum and the ordinary, transferred and first maps
in compatible Levi coordinates. -/
structure RealSingle (C : Tests.{0,0}) (W : Type k) [Group W] [TopologicalSpace W]
    (Z : Type z) [AddCommGroup Z] [Module ℂ Z] where
  A : Tests.{0,0}
  E : WeightedTransfer A W
  O : RealComponent A C
  R : RealInvariantRows O.N
  m : O.N.L
  least : ∀ i, m ≤ i
  proper : m ≠ O.N.top
  ψ : ∀ i j, (O.N.X j).tests.Test →ₗ[ℂ] (O.N.X i).Iac
  q : ∀ i, (O.N.X i).Iac →ₗ[ℂ] (O.N.X m).Iac
  diag : q m = LinearMap.id
  relation : ∀ j f, R.φ m j f - ψ m j f = ∑ i ∈ univ.filter (m < ·), q i (ψ i j f)
  tr : (O.N.X m).Iac →ₗ[ℂ] Z
  F : RealFirst.{0,0,w,r,k,l,p,z,x} C W Z
  B : RealFirst.{0,0,w,r,k,l,p,z,x} C W Z
  Q : RealFirst.{0,0,w,r,k,l,p,z,x} C W Z
  P : RealIntegralDatum.{w,r,k,l} E.target C W
  regular : Set (Dist E.target)
  eval : Dist E.target → Module.Dual ℂ Z

namespace RealSingle
variable {C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  {Z : Type z} [AddCommGroup Z] [Module ℂ Z] (D : RealSingle.{w,r,k,l,p,z,x} C W Z)

def compactAt (i : D.O.N.L) := (D.R.theta i D.O.N.top).comp D.O.test

def rationalAt (i : D.O.N.L) := (D.O.N.C.compactTheta (D.ψ i) D.O.N.top).comp D.O.test

def compactTheta := D.tr.comp (D.compactAt D.m)

def compactRational := D.tr.comp (D.rationalAt D.m)

def rationalTheta := D.tr.comp ((D.q D.O.N.top).comp (D.rationalAt D.O.N.top))

def dist (δ : Dist D.E.target) := D.O.dist (D.E.transfer.dualMap δ)

def integral (δ : Dist D.E.target) : Dist C :=
  (D.O.N.onTest (D.dist δ)).comp ((representative D.O.N.tests).comp D.O.test)

/-- Transfer duality, the principal identifications or projected stable links,
and the invariant comparison above the bottom. -/
def OrbitalData : Prop :=
  ∀ δ ∈ D.regular, (∀ v, D.R.I D.m (D.dist δ) v = D.eval δ (D.tr v)) ∧
    ∀ f, ∃ X : RealProperFibres.{l,b,y,0,0,0} D.P.F.coeff (fun i => (D.O.N.X i).Iac) ℂ,
      (∀ i, i ≠ D.m → ∀ v, X.lower i v = D.R.I i (D.dist δ) v) ∧
      ((D.P.row δ f = D.integral δ f ∧ D.F.first f = D.compactTheta f) ∨
        X.Expands D.m (fun t => D.P.S.stable (realIntegralRow D.P.N (D.P.dist δ))
          (D.P.F.groupAt t) (D.P.F.transfer t f)) D.F (D.eval δ) f (fun i => D.compactAt i f))

/-- Corresponding data on rational maps, with comparison of the outer
maps at interior Levis only. -/
def ThetaData : Prop :=
  ∀ f, ∃ X : RealProperFibres.{l,b,y,0,0,z} D.F.F.coeff (fun i => (D.O.N.X i).Iac) Z,
    (∀ i, i ≠ D.m → i ≠ D.O.N.top → ∀ v, X.lower i v = D.tr (D.q i v)) ∧
    X.lower D.O.N.top (D.rationalAt D.O.N.top f) = D.Q.first f ∧
    ((D.F.first f = D.compactTheta f ∧ D.B.first f = D.compactRational f ∧
      ∀ i, i ≠ D.m → ∀ v, X.lower i v = D.tr (D.q i v)) ∨
      X.Expands D.m (fun t => D.F.S.stable D.F.base (D.F.F.groupAt t) (D.F.F.transfer t f))
        D.B LinearMap.id f (fun i => D.rationalAt i f))

/-- Transfer carries stable distributions escaping a suitable compact set
to ordinary distributions escaping the prescribed compact set. -/
def Matches : Prop :=
  ∀ H : Set (rationalPoints D.O.M.G), IsCompact H →
    ∃ K, IsCompact K ∧ ∀ δ ∈ D.regular, D.P.M.Avoids (D.P.dist δ) K → D.O.M.Avoids (D.dist δ) H

/-- Compactness detected by evaluation on stable regular distributions. -/
def Detects (fin compact : Submodule ℂ Z) : Prop :=
  ∀ v ∈ fin, ∀ H, IsCompact H →
    (∀ δ ∈ D.regular, D.P.M.Avoids (D.P.dist δ) H → D.eval δ v = 0) → v ∈ compact

end RealSingle

/-- The two identities of IX.7.5, compactness of the difference and
reduction of the compact integral comparison to the compact theta comparison. -/
def RealSingleGeometryStatement : Prop :=
  RealIntegralLinkStatement → RealFirstComparisonStatement.{w,r,k,l,p,z,x,b,y} →
  RealCompactIntegralStatement.{0} → RealStableIntegralStatement.{w,r,k} →
  StableOrbitalComparisonStatement.{w,r,k,0} →
  EndoscopicFamily.EndoscopicThetaStatement.{0,0,w,r,0,k,l,0} →
  RealFirstIntegralStatement.{w,r,k,l} →
  ∀ {C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    {Z : Type z} [AddCommGroup Z] [Module ℂ Z] (D : RealSingle.{w,r,k,l,p,z,x} C W Z)
    (fin compact : Submodule ℂ Z), D.O.N.Bounded → RealSingle.OrbitalData.{w,r,k,l,p,z,x,b,y} D →
    RealSingle.ThetaData.{w,r,k,l,p,z,x,b,y} D → D.Matches → D.Detects fin compact →
    (∀ f, D.F.first f - D.compactTheta f ∈ fin) →
    (∀ δ ∈ D.regular, ∀ f, D.P.row δ f - D.integral δ f = D.eval δ (D.F.first f - D.compactTheta f)) ∧
    (∀ f, D.F.first f - D.compactTheta f =
      (D.B.first f - D.compactRational f) + (D.Q.first f - D.rationalTheta f)) ∧
    (∀ f, D.F.first f - D.compactTheta f ∈ compact) ∧
    (D.F.first = D.compactTheta → ∀ δ ∈ D.regular, D.P.row δ = D.integral δ)

end Langlands.Stabilization.Local.Archimedean
