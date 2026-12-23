import Langlands.Stabilization.Geometric.UnipotentMatchedTests
import Langlands.Stabilization.Geometric.UnipotentSourceLabels

/-! # Comparison on Levi products before induction

Separate the identification of a stable source, the transfer row at the
added place and the evaluations on constant terms at the original places.
-/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

attribute [local instance] OrbitalLevis.enumerate

namespace CoefficientCase

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}

namespace Enlargement

variable (Y : A.Enlargement S) (r : A.Z.unramifiedClasses A.V S → ℂ) (l : Y.I.Stable)

/-- Record the factor and its orbital value separately, retaining
multiplicities even when two classes have the same pair of values. -/
def rowEntries : Multiset (ℂ × ℂ) :=
  (Y.I.transferRow l).support.val.map fun k => (Y.I.transferRow l k, r k)

theorem transferredIntegral_eq_sum :
    Y.transferredIntegral r l = ((Y.rowEntries r l).map fun a => a.1 * a.2).sum := by
  rw [rowEntries, Multiset.map_map]
  rfl

end Enlargement

namespace StableLevel

variable (R : StableLevel A p S)

def rowEntries : R.Q.Term → Multiset (ℂ × ℂ)
  | .inl x => R.X.full.rowEntries (R.X.full.P.unramifiedOrbital R.X.unit)
      (R.X.full.factors x).2
  | .inr ⟨i,x⟩ => (R.X.sub i).rowEntries (R.X.r i) ((R.X.sub i).factors x).2

theorem integral_eq_sum (x : R.Q.Term) :
    R.Q.integral x = ((R.rowEntries x).map fun a => a.1 * a.2).sum := by
  rcases x with x | ⟨i,x⟩
  · exact (R.X.full.transferredIntegral_unit R.X.unit _).symm.trans
      (R.X.full.transferredIntegral_eq_sum _ _)
  · exact (R.X.sub i).transferredIntegral_eq_sum _ _

theorem integral_eq {x y : R.Q.Term} (h : R.rowEntries x = R.rowEntries y) :
    R.Q.integral x = R.Q.integral y := by
  rw [R.integral_eq_sum x, h, ← R.integral_eq_sum y]

end StableLevel

namespace IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S) (q : FinitePlace F)

/-- Compatibility with transfer of tests and their constant terms. For
omitted terms only those without a local reason for vanishing need to be
checked at the original places. -/
def MatchesTerms (P : FlagOrbits R.Q.Term (H.Flag R K))
    (f : A.T.space) (T : H.Matched R K f) : Prop :=
  (∀ x, P.orbit x = none → ¬ Nonempty (RamifiedIntegral q (R.Q.integral x)) →
    T.base.value x = 0) ∧
  (∀ y, P.flag y = none → H.flagIntegral R K y ≠ 0 → T.flagValue y = 0) ∧
  (∀ x b, P.orbit x = some b → T.base.value x = T.base.value (P.rep b)) ∧
  ∀ y z, P.flag y = some z → T.flagValue y = T.base.value (P.rep z.1)

/-- Data at the three sets of places for comparison along the Levi orbits. -/
structure Comparison where
  P : FlagOrbits R.Q.Term (H.Flag R K)
  labels : ∀ b g, P.FibreLabels.{_,_,u} (R.Q.weight R.W) (H.flagWeight R K) b g
  extra : ∀ b, P.AtPlace q R.Q.integral (H.flagIntegral R K) b
  rows : ∀ x b, P.orbit x = some b → R.rowEntries x = R.rowEntries (P.rep b)
  stable : ∀ y z, P.flag y = some z → H.flagIntegral R K y = H.flagIntegral R K (P.lift z)
  L : H.Sources R K
  M : StableLeviLabel.Changes.{u,v,w,r} F S
  aligned : ∀ (h : ∀ x, R.Q.StableSource x) (hk : ∀ e x, (K e).Q.StableSource x),
    L.Aligned h hk P M
  tests : H.TestLaws R K
  localTransfer : ∀ f, ∃ T : H.Matched R K f, H.MatchesTerms R K q P f T

variable {H R K q}

def Comparison.transport (D : H.Comparison R K q)
    (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (h : ∀ x, R.Q.StableSource x) (hk : ∀ e x, (K e).Q.StableSource x) :
    H.Transport R K q := by
  have hc := Sources.Aligned.coefficients D.L h hk D.P D.M hrec (D.aligned h hk)
  refine {
    P := D.P
    labels := D.labels
    extra := D.extra
    source := fun b => D.L.base.label h (D.P.rep b)
    value := fun b f => (R.Q.image (D.P.rep b)).val f
    stableIntegral := fun z => H.flagIntegral R K (D.P.lift z)
    omitProduct := ?_
    omitFlag := ?_
    product := ?_
    flag := ?_
  }
  · intro x hx
    apply or_iff_not_imp_left.mpr
    intro hn f
    obtain ⟨T, hT⟩ := D.localTransfer f
    exact (T.base.image_eval D.tests.supported x).trans (hT.1 x hx hn)
  · intro y hy
    apply or_iff_not_imp_left.mpr
    intro hn f
    obtain ⟨T, hT⟩ := D.localTransfer f
    exact (T.flag_eval D.tests hk y).trans (hT.2.1 y hy hn)
  · intro x b hx
    refine ⟨hc.1 x b hx, (R.integral_eq (D.rows x b hx)).trans
      (D.extra b).transferred.symm, ?_⟩
    intro f
    obtain ⟨T, hT⟩ := D.localTransfer f
    rw [T.base.image_eval D.tests.supported, T.base.image_eval D.tests.supported]
    exact hT.2.2.1 x b hx
  · intro y z hy
    refine ⟨hc.2 y z hy, D.stable y z hy, ?_⟩
    intro f
    obtain ⟨T, hT⟩ := D.localTransfer f
    rw [T.flag_eval D.tests hk, T.base.image_eval D.tests.supported]
    exact hT.2.2.2 y z hy

end IdentityAuxiliaries
end CoefficientCase
end Langlands.Stabilization.Geometric
