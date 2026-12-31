import Langlands.Endoscopy.Transfer.SemisimpleDescent

/-! # Extension of auxiliary tests from a semisimple slice -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Descent

open Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y V : StableSpace F} {s : Slice Y.θ V.H}

/-- Auxiliary coordinates over the downstairs slice, with a common central character. -/
structure TargetSlice (Y V : StableSpace F) (s : Slice Y.θ V.H) where
  j : rationalPoints V.H →* rationalPoints Y.H
  closed : IsClosedEmbedding j
  image : ∀ x, s.embed x = j x * s.point
  lift : rationalPoints V.J → rationalPoints Y.J
  embedding : IsClosedEmbedding lift
  projects : ∀ x, Y.E.project (lift x) = s.embed (V.E.project x)
  equivariant : ∀ m x, Y.S.action.act (j m) (lift x) = lift (V.S.action.act m x)
  center : rationalPoints Y.E.C.toGrp ≃* rationalPoints V.E.C.toGrp
  character : ∀ c, V.S.χ (center c) = Y.S.χ c
  translate : ∀ c x, lift (V.E.includeCenter (center c) * x) = Y.E.includeCenter c * lift x
  W : Set (rationalPoints V.J)
  clopen : IsClopen W
  central : ∀ c x, x ∈ W → V.E.includeCenter c * x ∈ W

namespace TargetSlice
variable (B : TargetSlice Y V s)

def tubeMap (p : rationalPoints Y.H × B.W) : rationalPoints Y.J :=
  Y.S.action.act p.1 (B.lift p.2.val)

/-- An open conjugation map and control of small conjugators between slice points. -/
def IsChart : Prop :=
  IsOpenMap B.tubeMap ∧ ∀ᶠ k in 𝓝 (1 : rationalPoints Y.H), ∀ x ∈ B.W, ∀ y ∈ B.W,
    Y.S.action.act k (B.lift x) = B.lift y → ∃ m, B.j m = k

def tube (K : OpenSubgroup (rationalPoints Y.H)) : Set (rationalPoints Y.J) :=
  {p | ∃ x ∈ B.W, ∃ k ∈ K, Y.S.action.act k (B.lift x) = p}

end TargetSlice

/-- The extension agrees with the given test on the slice and is constant
along the indicated small conjugations. The subgroup can be made arbitrarily small. -/
def SliceTubeStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Y V : StableSpace F} {s : Slice Y.θ V.H}
    (B : TargetSlice Y V s), B.IsChart → ∀ f : V.tests.Test,
    ∀ U ∈ 𝓝 (1 : rationalPoints Y.H), ∃ K : OpenSubgroup (rationalPoints Y.H),
      IsCompact (K : Set (rationalPoints Y.H)) ∧ (K : Set (rationalPoints Y.H)) ⊆ U ∧
      ∃ g : Y.tests.Test, Function.support g.val ⊆ B.tube K ∧
        ∀ x ∈ B.W, ∀ k ∈ K, g.val (Y.S.action.act k (B.lift x)) = f.val x

end Langlands.Endoscopy.Transfer.Descent
