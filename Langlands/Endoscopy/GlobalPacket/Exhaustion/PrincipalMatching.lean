import Langlands.Stabilization.Global.HeckeSystem

/-! # The principal summand in a system of Hecke transfers -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

/-- The unramified dual data away from the initial set are ordinary and
there is an element of the L-group over Frobenius. -/
def PrincipalPlaces {F : Type} [Field F] [NumberField F] (X : HeckeStage F) : Prop :=
  ∀ v ∉ X.V, (X.U.L v).twist = 1 ∧ (X.U.omega v).val = 1 ∧
    ∃ x, (x, Langlands.Stabilization.Global.frobenius) ∈ (X.U.L v).group

/-- Identity transfer on classes and on stable orbital evaluations with
single double coset pullback, including the level transfer conditions. -/
structure PrincipalMatching {F : Type} [Field F] [NumberField F] (X : HeckeStage F) where
  M : HeckeMatching X X
  orbital : M.orbital = X.stable
  bad : M.T.bad = X.V
  pull : ∀ v h g, M.T.pull v h g = Finsupp.single g 1
  related : ∀ v h a b, (M.T.embedding v h).Matches a b ↔ a = b
  classes : M.T.transfer.val = id
  lifts : M.Lifts
  level : ∀ S, X.V ⊆ S → M.AtLevel S

/-- Construct principal transfer from the ordinary unramified data and
the spherical action at every level of a single expansion. -/
def PrincipalMatchingStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (X : HeckeStage F),
    PrincipalPlaces X → X.Spherical →
    ∀ (I : X.D.space →ₗ[ℂ] ℂ) (R : X.U.LevelParts X.D),
      ExpandsAt X.V I R → Nonempty (PrincipalMatching X)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
