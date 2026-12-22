import Langlands.Stabilization.Geometric.UnipotentFlags

/-! # Reordering the flags by Levi endoscopy -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

/-- Common orbit indices for product occurrences `X` and endoscopic flags `Y`.
On the flag side the index also specifies an overgroup. The value `none` is
reserved for occurrences whose image or extra-place integral vanishes. -/
structure FlagOrbits (X : Type u) (Y : Type v) where
  Orbit : Type u
  finite : Fintype Orbit
  Over : Orbit → Type u
  overFinite : ∀ b, Fintype (Over b)
  iota : ∀ b, Over b → ℚ
  orbit : X → Option Orbit
  flag : Y → Option (Σ b, Over b)
  rep : Orbit → X
  lift : (Σ b, Over b) → Y
  orbit_rep : ∀ b, orbit (rep b) = some b
  flag_lift : ∀ z, flag (lift z) = some z

namespace FlagOrbits

attribute [local instance] finite overFinite

variable {X : Type u} {Y : Type v} {E : Type t} [AddCommGroup E] [Module ℂ E]
    (P : FlagOrbits X Y)

/-- Weighted counts in the two enumerations. -/
def Counts [Fintype X] [Fintype Y] (a : X → ℂ) (d : Y → ℂ) : Prop :=
  ∀ b g, (∑ y with P.flag y = some ⟨b,g⟩, d y) =
    (∑ x with P.orbit x = some b, a x) * (P.iota b g : ℂ)

/-- The weighted fundamental lemma on the representatives. -/
def IntegralLaw (r : X → ℂ) (s : Y → ℂ) : Prop :=
  ∀ b, r (P.rep b) = ∑ g, (P.iota b g : ℂ) * s (P.lift ⟨b,g⟩)

/-- Each factor separately descends to the chosen indices. For a flag the
coefficient and image depend only on the underlying Levi datum. -/
def Matches (c r : X → ℂ) (f : X → E) (k s : Y → ℂ) (h : Y → E) : Prop :=
  (∀ x, P.orbit x = none → r x = 0 ∨ f x = 0) ∧
  (∀ y, P.flag y = none → s y = 0 ∨ h y = 0) ∧
  (∀ x b, P.orbit x = some b → c x = c (P.rep b) ∧ r x = r (P.rep b) ∧ f x = f (P.rep b)) ∧
  (∀ y z, P.flag y = some z → k y = c (P.rep z.1) ∧ s y = s (P.lift z) ∧ h y = f (P.rep z.1))

private theorem collect {B : Type w} [Fintype X] [Fintype B] [DecidableEq B]
    (q : X → Option B)
    (a c r : X → ℂ) (f : X → E) (C R : B → ℂ) (U : B → E)
    (h0 : ∀ x, q x = none → r x = 0 ∨ f x = 0)
    (hm : ∀ x b, q x = some b → c x = C b ∧ r x = R b ∧ f x = U b) :
    (∑ x, (a x * c x * r x) • f x) =
      ∑ b, ((∑ x with q x = some b, a x) * C b * R b) • U b := by
  rw [← Finset.sum_fiberwise Finset.univ q, Fintype.sum_option]
  have hz : (∑ x with q x = none, (a x * c x * r x) • f x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rcases h0 x (Finset.mem_filter.mp hx).2 with he | he <;> simp [he]
  rw [hz, zero_add]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hc, hr, hf⟩ := hm x b (Finset.mem_filter.mp hx).2
  rw [hc, hr, hf]

theorem sum_eq [Fintype X] [Fintype Y] {a c r : X → ℂ} {f : X → E}
    {d k s : Y → ℂ} {h : Y → E} (hc : P.Counts a d) (hi : P.IntegralLaw r s)
    (hm : P.Matches c r f k s h) :
    (∑ x, (a x * c x * r x) • f x) = ∑ y, (d y * k y * s y) • h y := by
  rw [collect P.orbit a c r f (fun b => c (P.rep b)) (fun b => r (P.rep b))
    (fun b => f (P.rep b)) hm.1 hm.2.2.1,
    collect P.flag d k s h (fun z => c (P.rep z.1)) (fun z => s (P.lift z))
    (fun z => f (P.rep z.1)) hm.2.1 hm.2.2.2, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [hi, Finset.mul_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro g _
  rw [hc b g]
  dsimp only
  congr 1
  ring

end FlagOrbits

open GeometricRange

attribute [local instance] OrbitalLevis.enumerate

namespace CoefficientCase.IdentityAuxiliaries

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S)

/-- Reindexing data with the counting identity, the local weighted fundamental
lemma and separate compatibility of the factors for stable sources. -/
structure Reindexing [Fintype A.C.proper.reps.Index] where
  P : FlagOrbits R.Q.Term (H.Flag R K)
  counts : P.Counts (R.Q.weight R.W) (H.flagWeight R K)
  integrals : P.IntegralLaw R.Q.integral (H.flagIntegral R K)
  matches_of_stable : (∀ x, R.Q.StableSource x) →
    (∀ e x, (K e).Q.StableSource x) →
    P.Matches R.Q.coeff R.Q.integral R.Q.image
      (H.flagCoeff R K) (H.flagIntegral R K) (H.flagImage R K)

theorem block_eq_flags [Fintype A.C.proper.reps.Index] (I : H.Reindexing R K)
    (hp : A.ζ.IsUnipotentPart A.V p)
    (hEll : R.X.full.EllipticInputs ∧ ∀ i, (R.X.sub i).EllipticInputs)
    (hprod : R.X.full.ProductLaws R.Q.full ∧ ∀ i, (R.X.sub i).ProductLaws (R.Q.sub i))
    (hst : ∀ x, R.Q.StableSource x) (hst' : ∀ e x, (K e).Q.StableSource x)
    (hsmall : ∀ e, H.residual e = (K e).stableVector) :
    R.X.block R.W p = A.C.properSum elliptic p + R.contribution := by
  rw [R.Q.block_eq_products R.W hp hEll hprod, ← H.sum_flags R K hsmall]
  exact I.P.sum_eq I.counts I.integrals (I.matches_of_stable hst hst')

end CoefficientCase.IdentityAuxiliaries
end Langlands.Stabilization.Geometric
