import Langlands.Stabilization.Local.Weighted.StableCentral

/-! # The remaining logarithmic coefficient on the stable kernel -/

noncomputable section
open Filter Topology
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.LogGerm Expansions

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {S : StableInputs t L}
  {D : StableClassParameter M} {c : D.T} {laws : DescentLaws.{0}}

namespace StableCentralChart

variable (A : StableCentralChart S D c laws)

/-- The assertion of MW I.5.13 in the induction quotient of the chart.
The induced distribution is obtained by testing against the constant term. -/
def InductionLift : Prop :=
  ∀ x, A.test.flip x ∈ stableDual X.tests (sourceRows X S.ambient) →
    x ∈ LinearMap.range (stableInclusion (D.atClass c) (sourceRows M S.levi) A.row.r)

/-- A coefficient comes from the quotient of stable inputs. -/
def LiftAt (J : Submodule ℤ (A.I → ℤ)) (v : D.inputs S.levi c) : Prop :=
  A.row.sigma J v ∈ LinearMap.range
    (stableCoefficient (D.atClass c) (sourceRows M S.levi) A.row.r (rationalU F A.N A.row.S A.row.n J))

/-- A linear factorization of the coefficient through the stable quotient. -/
abbrev LiftMap (J : Submodule ℤ (A.I → ℤ)) :=
  D.inputs S.levi c →ₗ[ℂ] rationalU F A.N A.row.S A.row.n J ⊗[ℂ]
    (D.inputs S.levi c ⧸ stableAnn (D.atClass c) (sourceRows M S.levi) A.row.r)

end StableCentralChart

/-- The expansion used in III.1.2 on a positive-rank chart. It only presupposes
stable lifts of the nonmaximal ambient coefficients. -/
structure LeadingDevelopment (P : StabilityDomain) (B : LocalSystemB X)
    (A : StableCentralChart S D c laws) (v : D.inputs S.levi c) where
  walls : A.row.S = A.walls
  greatest : Submodule ℤ (A.I → ℤ)
  member : greatest ∈ classes A.row.S A.row.n
  contains : ∀ α ∈ A.row.S, α ∈ greatest
  lower : ∀ J ∈ classes A.row.S A.row.n, J ≠ greatest → A.LiftAt J v
  H : Type
  [finite : Fintype H]
  middle : H → StableMiddle P S A.I
  expansion : ∀ f, ∃ g,
    Equivalent A.walls A.d (fun a => S.integral B (A.translated v a) f) g ∧
    germ F A.I g = germ F A.I (fun _ => S.integral B v.val f) + A.top v f +
      ∑ i, germ F A.I fun a => (middle i).rows.integral B ((middle i).coefficient a).val f

attribute [instance] LeadingDevelopment.finite

end Langlands.Stabilization.Local.Weighted
