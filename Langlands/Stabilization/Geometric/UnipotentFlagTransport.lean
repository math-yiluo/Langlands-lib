import Langlands.Stabilization.Geometric.UnipotentFlagWeights

/-! # Matching the terms over one orbit of Levi data

The coefficient comes from a stable label at the enlarged set. The
original-place factor is compared by evaluating the respective images on
tests. The extra-place integral is computed at a single good place.
-/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {S : Finset (Place F)}

/-- The same stable elliptic coefficient, with compatible auxiliary data,
used for a Levi product and for the flags above it. -/
structure StableLeviLabel (F : Type u) [Field F] [NumberField F] (S : Finset (Place F)) where
  B : CoefficientCase.{u,v,w,r} F
  places : B.V = S
  quasi : B.G.toMultipleGroup.IsQuasiSplit
  δ : ↥B.D.Δ
  elliptic : δ.val ∈ B.C.Δell
  admissible : B.D.admissibleΔE δ.val

def StableLeviLabel.coeff (D : StableLeviLabel.{u,v,w,r} F S) : ℂ :=
  D.B.C.stable .elliptic D.quasi D.δ

/-- At a ramified datum the endoscopic expression vanishes. -/
structure RamifiedIntegral (q : FinitePlace F) (a : ℂ) where
  model : UnramifiedLeviSplitting.{u,u,u}
  place : model.Place ↪ FinitePlace F
  v : model.Place
  at_q : place v = q
  ambient : model.Levi
  element : model.endoClasses {v}
  inputs : model.SingleInputs ambient v
  ramified : inputs.ramified
  transferred : model.transferred ambient {v} element = a

omit [NumberField F] [DecidableEq (Place F)] in
theorem RamifiedIntegral.eq_zero {q : FinitePlace F} {a : ℂ} (M : RamifiedIntegral q a)
    (hsingle : UnramifiedLeviSingleStatement.{u,u,u}) : a = 0 := by
  rw [← M.transferred, hsingle M.model M.ambient M.v M.inputs M.element]
  exact M.inputs.endoscopic_eq_zero M.ramified M.element

attribute [local instance] OrbitalLevis.enumerate

namespace CoefficientCase.IdentityAuxiliaries

variable {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V}
    (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S) (q : FinitePlace F)

/-- Transfer and normalization inputs on representatives. `value` gives
the common distribution at the original places and `stableIntegral` gives
the stable integral for each extension at the added place. -/
structure Transport where
  P : FlagOrbits R.Q.Term (H.Flag R K)
  labels : ∀ b g, P.FibreLabels.{_,_,u} (R.Q.weight R.W) (H.flagWeight R K) b g
  extra : ∀ b, P.AtPlace q R.Q.integral (H.flagIntegral R K) b
  source : P.Orbit → StableLeviLabel.{u,v,w,r} F S
  value : P.Orbit → A.T.space → ℂ
  stableIntegral : (Σ b, P.Over b) → ℂ
  omitProduct : ∀ x, P.orbit x = none →
    Nonempty (RamifiedIntegral q (R.Q.integral x)) ∨ ∀ f, (R.Q.image x).val f = 0
  omitFlag : ∀ y, P.flag y = none →
    H.flagIntegral R K y = 0 ∨ ∀ f, (H.flagImage R K y).val f = 0
  product : ∀ x b, P.orbit x = some b →
    R.Q.coeff x = (source b).coeff ∧
    R.Q.integral x = (extra b).model.transferred (extra b).ambient {(extra b).v} (extra b).element ∧
    ∀ f, (R.Q.image x).val f = value b f
  flag : ∀ y z, P.flag y = some z →
    H.flagCoeff R K y = (source z.1).coeff ∧ H.flagIntegral R K y = stableIntegral z ∧
    ∀ f, (H.flagImage R K y).val f = value z.1 f

namespace Transport

variable {H R K q} (D : H.Transport R K q)

theorem matches_orbits (hsingle : UnramifiedLeviSingleStatement.{u,u,u}) :
    D.P.Matches R.Q.coeff R.Q.integral R.Q.image
      (H.flagCoeff R K) (H.flagIntegral R K) (H.flagImage R K) := by
  have hrep b := D.product _ _ (D.P.orbit_rep b)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases D.omitProduct x hx with M | h
    · exact Or.inl (M.elim fun m => m.eq_zero hsingle)
    exact Or.inr (Subtype.ext (LinearMap.ext h))
  · intro y hy
    exact (D.omitFlag y hy).imp_right (fun h => Subtype.ext (LinearMap.ext h))
  · intro x b hx
    obtain ⟨hc, hr, hf⟩ := D.product x b hx
    exact ⟨hc.trans (hrep b).1.symm, hr.trans (hrep b).2.1.symm,
      Subtype.ext (LinearMap.ext (fun f => (hf f).trans ((hrep b).2.2 f).symm))⟩
  · intro y z hy
    obtain ⟨hc, hr, hf⟩ := D.flag y z hy
    have hs := D.flag _ _ (D.P.flag_lift z)
    exact ⟨hc.trans (hrep z.1).1.symm, hr.trans hs.2.1.symm,
      Subtype.ext (LinearMap.ext (fun f => (hf f).trans ((hrep z.1).2.2 f).symm))⟩

def reindexing [Fintype A.C.proper.reps.Index]
    (hweyl : LeviRearrangementStatement.{u,u,u,u})
    (hsingle : UnramifiedLeviSingleStatement.{u,u,u}) : H.Reindexing R K where
  P := D.P
  counts := D.P.counts_of_labels _ _ hweyl D.labels
  integrals := D.P.integralLaw_of_single q _ _ hsingle D.extra
  matches_of_stable _ _ := D.matches_orbits hsingle

end Transport
end CoefficientCase.IdentityAuxiliaries
end Langlands.Stabilization.Geometric
