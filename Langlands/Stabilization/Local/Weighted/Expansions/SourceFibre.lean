import Langlands.Endoscopy.GeometricTransfer.SemisimpleSupport
import Langlands.Stabilization.Local.Weighted.Expansions.Sigma

/-! # Semisimple support for logarithmic tensors -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v w z t

/-- One filter on the regular indices for the union of the indicated fibres. -/
def supportFilter {X : Type*} {T : Type*} [TopologicalSpace T] (p : X → T) (S : Set T) :
    Filter X := ⨆ c ∈ S, classFilter p c

/-- Stable regular evaluations in coordinates which already use stable tests. -/
def diagonalRows (A : Tests.{u,v}) (i : A.Index) : A.Index →₀ ℂ := Finsupp.single i 1

/-- Transport the coefficient of a class along an identification of its germ
space and an equality of its two distribution submodules. -/
def changeFibre {A : Tests.{u,v}} {D D' : Submodule ℂ (Dist A)} (h : D = D')
    {T : Type w} [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] A.Q)
    {U : Type z} [AddCommGroup U] [Module ℂ U] {U' : Type t} [AddCommGroup U'] [Module ℂ U']
    (e : U ≃ₗ[ℂ] U') :
    U ⊗[ℂ] (D ⧸ testAnnihilator (D.subtype.flip.comp r)) ≃ₗ[ℂ]
    U' ⊗[ℂ] (D' ⧸ testAnnihilator (D'.subtype.flip.comp r)) := by
  subst D'
  exact TensorProduct.congr e (LinearEquiv.refl ℂ _)

/-- Fibre identification for ordinary and stable tests, and compatibility of
transport with testing against a constant term. -/
def SourceFibreStatement : Prop :=
  (∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : Type v) [TopologicalSpace T]
    [ZeroDimensionalSpace T] [T2Space T] (S : Set T), S.Finite →
    (∀ (M : SourceSpace F) (O : Set (rationalPoints M.G)) (P : OrbitParameter M.α T),
      JordanParameter M.α P.value → OrbitRepresentatives M.α O →
      (∀ s, TwistedSemisimple M.α s → (s ∈ O ↔ P.value s ∈ S)) →
      sourceOver M O = geometricAt M.tests (supportFilter (sourceTests M.d P).index S)) ∧
    (∀ (Y : StableSpace F) (O : Set (rationalPoints Y.H)) (P : StableParameter Y.E T),
      JordanParameter Y.θ P.value → OrbitRepresentatives Y.θ O →
      (∀ s, TwistedSemisimple Y.θ s → (s ∈ O ↔ P.value s ∈ S)) →
      stableOver Y O = stableFibre (supportFilter (stableTests Y.s P).index S)
        (diagonalRows Y.tests))) ∧
  (∀ (A : Tests.{u,v}) (D D' : Submodule ℂ (Dist A)) (h : D = D')
    (T : Type w) [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] A.Q)
    (U : Type z) [AddCommGroup U] [Module ℂ U] (U' : Type t) [AddCommGroup U'] [Module ℂ U']
    (e : U ≃ₗ[ℂ] U') (x : U ⊗[ℂ] (D ⧸ testAnnihilator (D.subtype.flip.comp r))) (f : T),
    testCoefficient U' (D'.subtype.flip.comp r) (changeFibre h r e x) f =
      e (testCoefficient U (D.subtype.flip.comp r) x f))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.SourceFibreStatement
