import Langlands.Stabilization.Local.Weighted.StableRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerReduction

/-! # Stable rows in the restriction of an endoscopic logarithmic sum -/

noncomputable section
open Classical Filter
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Expansions

variable {A : Tests.{0,0}} {p : Filter A.Index}
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ} {I K : Type} [Fintype I] [Fintype K]
  {W : Type} [Group W] [TopologicalSpace W] {L : WeightedTransfer A W}
  {X : CoefficientTransfer p L F I K} (R T : EndoscopicRow.{0,0,0,0,0} X N)
  (J : Submodule ℤ (I → ℤ))

/-- Coordinates for the projection from the endoscopic sum for `R` to the
parameter set for the restriction `T`. Both sums use the same Levi transfer. -/
structure EndoscopicRestriction where
  member : J ∈ classes R.S R.n
  rank : T.n = R.n
  roots : T.S = rootsIn R.S J
  logs : rationalU F N T.S T.n J ≤ rationalU F N R.S R.n J
  ann : orbitalAnn p T.r ≤ orbitalAnn p R.r
  project : R.Slots J → T.Slots J
  subsystem : ∀ i, T.S' (project i).1 = rootsIn (R.S' i.1) i.2.val
  smallerAnn : ∀ i, orbitalAnn X.p' (T.r' (project i).1) ≤ orbitalAnn X.p' (R.r' i.1)
  H : Type
  [comm : CommGroup H]
  Z : Subgroup H
  ZJ : Subgroup H
  inclusion : Z ≤ ZJ
  finite : Z.relIndex ZJ ≠ 0
  P : R.Slots J → Subgroup H
  Q : T.Slots J → Subgroup H
  fibres : ClassFibres Finset.univ Finset.univ project Z ZJ
  upper : ∀ i, Z ≤ P i ∧ P i ≤ Q (project i) ∧ matrixCenterIndex (R.E i.1).datum = Z.relIndex (P i)
  lower : ∀ j, ZJ ≤ Q j ∧ matrixCenterIndex (T.E j.1).datum = ZJ.relIndex (Q j)

attribute [instance] EndoscopicRestriction.comm

namespace EndoscopicRestriction

variable {R T J} (D : EndoscopicRestriction R T J)

def map : T.Ambient J →ₗ[ℂ] R.Ambient J := TensorProduct.map (Submodule.inclusion D.logs)
  ((orbitalAnn p T.r).mapQ (orbitalAnn p R.r) LinearMap.id D.ann)

def factor (i : R.Slots J) : ℂ := ((D.P i).relIndex (D.Q (D.project i)) : ℂ)⁻¹

/-- The comparison of III.1.2(i) in the ordinary quotient of the primed
Levi, before transfer. The two coefficients have stable lifts by construction. -/
def StableComparison (δ : stableFibre X.p' X.s) : Prop :=
  ∀ i : R.Slots J, let j := D.project i
    ∀ h : rationalU F N (T.S' j.1) T.n j.2.val ≤ rationalU F N (R.S' i.1) R.n i.2.val,
    stableCoefficient X.p' X.s (R.r' i.1) (rationalU F N (R.S' i.1) R.n i.2.val)
      (R.stableTerm J i δ) = D.factor i •
        TensorProduct.map (Submodule.inclusion h)
          ((orbitalAnn X.p' (T.r' j.1)).mapQ (orbitalAnn X.p' (R.r' i.1)) LinearMap.id (D.smallerAnn i))
          (stableCoefficient X.p' X.s (T.r' j.1) (rationalU F N (T.S' j.1) T.n j.2.val)
            (T.stableTerm J j δ))

/-- The comparison of the ordinary orbital weights on bases of the given class. -/
def SameWeights (J : Submodule ℤ (I → ℤ)) (O : OrbitalWeights.{0,0,0,0,0,0} R)
    (U : OrbitalWeights.{0,0,0,0,0,0} T) : Prop :=
  ∀ k, ∃ l, O.basis k = U.basis l ∧ ∀ B ∈ basesIn R.S R.n J, O.weight k B = U.weight l B

end EndoscopicRestriction
end Langlands.Stabilization.Local.Weighted
