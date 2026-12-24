import Langlands.Stabilization.Local.Weighted.Expansions.SigmaInduction

/-! # Restriction of a stable row to a lattice class -/

noncomputable section
open Classical Filter
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Expansions

/-- Representatives above one restriction of central parameters. The sets
`a` and `b` contain only parameters contributing to the class. -/
structure ClassFibres {ι κ H : Type} [CommGroup H] (a : Finset ι) (b : Finset κ)
    (π : ι → κ) (Z ZJ : Subgroup H) where
  rep : ι → H
  base : κ → H
  modulo : ∀ i ∈ a, (base (π i))⁻¹ * rep i ∈ ZJ
  distinct : ∀ i ∈ a, ∀ k ∈ a, (rep i)⁻¹ * rep k ∈ Z → i = k
  complete : ∀ j ∈ b, ∀ z ∈ ZJ, ∃ i ∈ a, π i = j ∧ (base j * z)⁻¹ * rep i ∈ Z

variable {A : Tests.{0,0}} {p : Filter A.Index} {s : A.Index → A.Index →₀ ℂ}
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ} {I : Type} [Fintype I]
  {W : Type} [Group W] [TopologicalSpace W]
  (R T : StableRow.{0,0,0,0,0,0} p s F N I W) (J : Submodule ℤ (I → ℤ))

/-- Roots for the identity parameter or a proper endoscopic term. -/
def Expansions.StableRow.rootsAt : Option R.U → Finset (I → ℤ)
  | none => R.S
  | some i => R.S' i

/-- Only elliptic parameters carrying the specified class enter the sum. -/
def Expansions.StableRow.active : Finset (Option R.U) :=
  Finset.univ.filter fun i => R.elliptic i ∧ J ∈ R.indices i

/-- Comparison data between the original row `R` and the row `T` for the
root subsystem attached to `J`. The two families of fixed centers are
expressed as subgroups of a common torus group. -/
structure StableRestriction where
  member : J ∈ classes R.S R.n
  rank : T.n = R.n
  roots : T.S = rootsIn R.S J
  basis : ∀ k, ∃ l, R.D k = T.D l ∧ ∀ B ∈ basesIn R.S R.n J, R.b k B = T.b l B
  logs : rationalU F N T.S T.n J ≤ rationalU F N R.S R.n J
  ann : orbitalAnn p T.r ≤ orbitalAnn p R.r
  project : Option R.U → Option T.U
  unit : project none = none
  elliptic : ∀ i ∈ R.active J, T.elliptic (project i)
  subsystem : ∀ i ∈ R.active J, T.rootsAt (project i) = rootsIn (R.rootsAt i) J
  H : Type
  [comm : CommGroup H]
  P : Option R.U → Subgroup H
  Q : Option T.U → Subgroup H
  fibres : ClassFibres (R.active J) (T.active J) project (P none) (Q none)
  finite : (P none).relIndex (Q none) ≠ 0
  upper : ∀ i ∈ R.active J, P none ≤ P i ∧ P i ≤ Q (project i) ∧ R.index i = (P none).relIndex (P i)
  lower : ∀ j ∈ T.active J, Q none ≤ Q j ∧ T.index j = (Q none).relIndex (Q j)

attribute [instance] StableRestriction.comm

namespace StableRestriction

variable {R T J} (D : StableRestriction R T J)

/-- Tensor the inclusion on logarithmic spaces with the projection on
induction quotients. -/
def map := TensorProduct.map (Submodule.inclusion D.logs)
  ((orbitalAnn p T.r).mapQ (orbitalAnn p R.r) LinearMap.id D.ann)

/-- Inverse index from the endoscopic group to its class subsystem. -/
def factor (i : Option R.U) : ℂ := ((D.P i).relIndex (D.Q (D.project i)) : ℂ)⁻¹

/-- The induction hypothesis for the nonidentity endoscopic terms, after
projection to the original quotient. -/
def Smaller (v : stableFibre p s) : Prop :=
  ∀ i ∈ R.active J, i ≠ none → R.entry J v i = D.factor i • D.map (T.entry J v (D.project i))

end StableRestriction
end Langlands.Stabilization.Local.Weighted
