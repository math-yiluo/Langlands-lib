import Langlands.Stabilization.Local.Weighted.EndoscopicRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.FibreComparison

/-! # The two unipotent developments for untwisted comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.LogGerm Expansions
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

section

variable {A : Tests.{0,0}} {p : Filter A.Index} {N : ℕ} {I K : Type} [Fintype I] [Fintype K]
  {W : Type} [Group W] [TopologicalSpace W] {e : WeightedTransfer A W}
  {Y : CoefficientTransfer p e F I K} {R : EndoscopicRow.{0,0,0,0,0} Y N}
  (O : OrbitalWeights.{0,0,0,0,0,0} R) (δ : stableFibre Y.p' Y.s)

/-- Use either the identity recursion or a comparison on the strictly smaller
root subsystems, without a comparison hypothesis for the full root system. -/
inductive UnipotentFormula
  | identity (D : IdentityTerms (R := R) δ)
  | sum (smaller : ∀ J ∈ classes R.S R.n, rootsIn R.S J ⊂ R.S →
      ∃ (T : EndoscopicRow.{0,0,0,0,0} Y N) (D : EndoscopicRestriction R T J)
        (U : OrbitalWeights.{0,0,0,0,0,0} T),
        D.StableComparison δ ∧ EndoscopicRestriction.SameWeights J O U ∧
          rhoEndoscopicJ T J δ = U.rho J (Y.fibre δ))

variable {O δ}

def UnipotentFormula.rho (D : UnipotentFormula O δ) (J : Submodule ℤ (I → ℤ)) :
    R.Ambient J :=
  match D with
  | .identity T => rhoIdentityJ (T.recursion O δ) J T.v
  | .sum _ => rhoEndoscopicJ R J δ

end

set_option maxHeartbeats 1600000 in
/-- The comparison at a single stable input above the identity. The constant
terms and the functions on generic translates use the same pair of rows. -/
structure UnipotentDevelopment (U : ComparisonDomain) (C : ComparisonInputs t L)
    (laws : DescentLaws.{0}) (i : C.E.Idx) (D : StableFibres (C.E.levi i).Y) where
  Z : SourceParameters M {1}
  H : CentralChart L {1}
  P : LocalPull (C.E.ambient i) D (D.Q.value 1) Z H.I
  N : ℕ
  pos : 0 < N
  R : LocalCoefficient laws H P N
  weights : OrbitalWeights.{0,0,0,0,0,0} R.row
  δ : stableFibre P.transfer.p' P.transfer.s
  formula : UnipotentFormula weights δ
  T : Type
  [finite : Fintype T]
  middle : T → MiddleTerm U t L H.I
  primed : Torus F P.K → stableGeom (C.E.levi i).Y
  moves : ∀ᶠ a in 𝓝 (1 : Torus F H.I), (∀ α ∈ H.S, eval α a ≠ 1) →
    (C.E.levi i).transfer.dualMap (primed (torusMap P.mat a)).val =
      moveInput H (P.transfer.fibre δ).val a
  ordinary : R.Develops (fun a => C.invariant.integral (moveInput H (P.transfer.fibre δ).val a))
    (C.invariant.integral (P.transfer.fibre δ).val)
    (fun f => ∑ j, germ F H.I fun a => (middle j).rows.invariant.integral
      ((middle j).coefficient a).val f) (fun J => weights.rho J (P.transfer.fibre δ))
  endoscopic : R.Develops
    (fun a => (C.E.ambient i).individual (C.stable i) (primed (torusMap P.mat a)).val)
    ((C.E.ambient i).individual (C.stable i) δ.val)
    (fun f => ∑ j, germ F H.I fun a => (middle j).rows.E.integral (middle j).rows.stable
      ((middle j).coefficient a).val f) formula.rho

attribute [instance] UnipotentDevelopment.finite

/-- The image of the sum of the stable fibres over the identity parameters. -/
def LeviTransfers.unipotentSpan (E : LeviTransfers L) (D : E.Fibres) :
    Submodule ℂ (Dist M.tests) :=
  ⨆ i, ((D i).over ((D i).Q.value 1)).map (E.levi i).transfer.dualMap

end Langlands.Stabilization.Local.Weighted
