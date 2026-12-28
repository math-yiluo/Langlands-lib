import Langlands.Stabilization.Descent.NonstandardEquisingular
import Langlands.Stabilization.Descent.NonstandardLogarithms
import Langlands.Endoscopy.Weighted.WeightedShift
import Langlands.Endoscopy.Weighted.ShiftTransport

/-! # From regular to geometric support in the nonstandard weighted identity -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard.Weighted

open Filter Topology Endoscopy.SimultaneousTransfer Endoscopy.Weighted CharZeroLocalField
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.Unramified Endoscopy.Weighted.LogGerm

universe u v w t r

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} {A B : Tests.{u,v}}
  {S : Finset (I → ℤ)} {E : Tower.{u,v,w} A} {H : Tower.{u,v,w} B}

/-- Shifts by the split centre, with an integral map from the common torus. -/
structure Shifts (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : Finset (I → ℤ)) (A : Tests.{u,v}) where
  J : Type
  [finite : Fintype J]
  roots : Finset (J → ℤ)
  matrix : J → I → ℤ
  units : UnitPullback F S roots matrix
  act : Torus F J → OrbitalTranslation A

attribute [instance] Shifts.finite

def Shifts.AuxiliaryData (X : Shifts F S A) (E : Tower.{u,v,w} A) (δ : Dist A) : Prop :=
  ∀ n, (E.data n).ShiftData X.roots coordinateRadius (fun a => (X.act a).onDist) δ

variable [Fintype I] {C : Type r} [TopologicalSpace C]

abbrev Shifts.common (X : Shifts F S A) (a : Torus F I) :=
  X.act (torusMap X.matrix a)

/-- A neighborhood on the semisimple quotient. For each class the
generic translates lie in equisingular classes with regular generators
in the prescribed exponential neighborhood. -/
structure Neighborhood (X : Shifts F S A) (E : Tower.{u,v,w} A) (H : Tower.{u,v,w} B)
    (m : Matching B A) (p : A.Index → C) (Z : Set C) (U : Set A.Index) : Prop where
  moves : ∀ z ∈ Z, ∀ᶠ a in 𝓝 (1 : Torus F I), (∀ α ∈ S, eval α a ≠ 1) →
    ∃ (σ : C → C) (P : ClassPair E H m), Continuous σ ∧
      (∀ i, p ((X.common a).index i) = σ (p i)) ∧
      P.first.near = classFilter p (σ z) ∧
      ∀ᶠ i in P.first.near, i ∈ m.regular → i ∈ U

/-- Auxiliary estimates on each side and compatibility of the translated
matching rows on the common torus. -/
structure Deformation (X : Shifts F S A) (Y : Shifts F S B)
    (E : Tower.{u,v,w} A) (H : Tower.{u,v,w} B) (m : Matching B A)
    (T : B.Q →ₗ[ℂ] A.Q) (p : A.Index → C) (Z : Set C) : Prop where
  rows : ∀ᶠ a in 𝓝 (1 : Torus F I), TranslatedRows m (Y.common a) (X.common a) 1
  lifts : ∀ z ∈ Z, ∀ δ ∈ geometricAt A (classFilter p z),
    X.AuxiliaryData E δ ∧ Y.AuxiliaryData H (T.dualMap δ)

def NonstandardWeightedGermStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F], 5 < residueChar F →
    ∀ (I : Type) [Fintype I] (S : Finset (I → ℤ)), SmallRootCoordinates S →
    ∀ (A B : Tests.{u,v}) [TopologicalSpace A.Index]
      (E : Tower.{u,v,w} A) (H : Tower.{u,v,w} B) (m : Matching B A)
      (T : B.Q →ₗ[ℂ] A.Q), m.IsTransfer T → Dense m.regular →
      (∀ f : A.Q, Continuous fun i => A.eval i f) →
    ∀ (C : Type r) [TopologicalSpace C] (p : A.Index → C) (Z : Set C) (U : Set A.Index)
      (X : Shifts F S A) (Y : Shifts F S B),
      Neighborhood X E H m p Z U → Deformation X Y E H m T p Z →
      ∀ (n : E.Node) (l : H.Node) (c : ℂ),
        (∀ i ∈ U ∩ m.regular, E.s n (A.eval i) = c * H.s l (T.dualMap (A.eval i))) →
        ∀ δ ∈ geometric A (fun z : Z => classFilter p z.val),
          E.s n δ = c * H.s l (T.dualMap δ)

end Langlands.Stabilization.Descent.Nonstandard.Weighted
