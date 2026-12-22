import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-! # Orbit counts for the geometric Levi rearrangement -/

noncomputable section

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- One marked point for an action of a finite Weyl or outer automorphism
group. Only the orbit of this point contributes to the count. -/
structure MarkedAction where
  group : Type u
  [grp : Group group]
  [finite : Finite group]
  space : Type u
  [action : MulAction group space]
  point : space

attribute [instance] MarkedAction.grp MarkedAction.finite MarkedAction.action

namespace MarkedAction

variable (X : MarkedAction.{u})

/-- Orbit as a type, without any choice of coset representatives. -/
abbrev Orbit := ↥(MulAction.orbit X.group X.point)

/-- Stabilizer in the acting group. -/
abbrev stab := MulAction.stabilizer X.group X.point

end MarkedAction

/-- Weyl action on Levis containing a fixed minimum, and the action of the
relative Weyl group on the elliptic data of the marked Levi. The kernel
of `project` is the Weyl group of the minimum in that Levi. -/
structure LeviWeylAction where
  levis : MarkedAction.{u}
  relative : MarkedAction.{u}
  project : levis.stab →* relative.group
  onto : Function.Surjective project

/-- `|W^R_0| / |W^G_0|` for the marked Levi `R` of `G`. -/
def LeviWeylAction.ratio (X : LeviWeylAction) : ℂ :=
  (Nat.card X.project.ker : ℂ) / Nat.card X.levis.group

/-- The actions belonging to a pair `(R', G')` in Arthur's (9.14).
`prime` acts on the Levis of `G'`, `outer` on their Weyl orbits.
`ambient` acts on the Levis of `G*` and on the elliptic data of `R`.
`extensions` acts by `Out_G(R')` on extensions of `R'` to `G*`. -/
structure LeviPairOrbit where
  prime : LeviWeylAction.{u}
  outer : MarkedAction.{u}
  ambient : LeviWeylAction.{u}
  extensions : MarkedAction.{u}
  /-- The map to `W(R)_{R'}` with kernel `Out_R(R')`. -/
  restrict : extensions.group →* ambient.relative.stab
  restrict_onto : Function.Surjective restrict
  /-- The map from `Out_G(R')_{G'}` to `Out_G(G')_{R'}`. -/
  forget : extensions.stab →* outer.stab
  forget_onto : Function.Surjective forget
  /-- Elements induced by conjugation in the dual group of `G'`. -/
  inner : forget.ker ≃* prime.relative.group
  /-- Orders of the fixed-centre quotients for `G'` and `R'`. -/
  centerG : ℕ
  centerR : ℕ
  centerG_pos : 0 < centerG
  centerR_pos : 0 < centerR
  /-- Common ratio of orders of the global locally trivial kernels, by Levi descent. -/
  kernelRatio : ℚ

namespace LeviPairOrbit

variable (X : LeviPairOrbit.{u})

/-- Labels on the side of the sum over `G'` and its Levi subgroups. -/
abbrev Left := X.outer.Orbit × X.prime.levis.Orbit

/-- Labels on the side of the sum over `R`, `R'` and the extensions. -/
abbrev Right := X.ambient.levis.Orbit × X.ambient.relative.Orbit × X.extensions.Orbit

/-- Global group coefficient `ι(G*,G')` in the elliptic case. -/
def groupCoefficient : ℂ :=
  (X.kernelRatio : ℂ) / X.centerG / Nat.card X.outer.group

/-- The coefficient `ι(R,R')` after global Levi descent. -/
def leviCoefficient : ℂ :=
  (X.kernelRatio : ℂ) / X.centerR / Nat.card X.restrict.ker

/-- The coefficient `ι_{R'}(G*,G')` in the elliptic case. -/
def extensionCoefficient : ℂ := (X.centerR : ℂ) / X.centerG

/-- The coefficient of each left label. -/
def leftWeight : ℂ := X.groupCoefficient * X.prime.ratio

/-- The coefficient of each right label. -/
def rightWeight : ℂ := X.ambient.ratio * X.leviCoefficient * X.extensionCoefficient

end LeviPairOrbit

/-- The labels above a given orbit class are identified by transport of
representatives with the indicated individual orbits. -/
def OrbitLabels {P : Type u} {I : Type v} (π : I → P) (T : P → Type w) : Prop :=
  ∀ p, Nonempty ({i | π i = p} ≃ T p)

/-- Compare two sums of an invariant family on the common orbit classes,
including finiteness of both summands on the original labels. -/
def OrbitRearrangement {P : Type u} {I : Type v} {J : Type w}
    (π : I → P) (ρ : J → P) (a b : P → ℂ) : Prop :=
  ∀ s : P → ℂ, (Function.support s).Finite →
    (Function.support fun i => a (π i) * s (π i)).Finite ∧
    (Function.support fun j => b (ρ j) * s (ρ j)).Finite ∧
    (∑ᶠ i, a (π i) * s (π i)) = ∑ᶠ j, b (ρ j) * s (ρ j)

/-- Weyl normalization, the two multiplicities in Lemma 10.2, the full
rearrangement on the contributing elliptic pair classes, and change of
Weyl group on the Levi classes coming from an inner form. -/
def LeviRearrangementStatement : Prop :=
  (∀ X : LeviWeylAction.{r},
    (Nat.card X.levis.Orbit : ℂ) * X.ratio = (Nat.card X.relative.group : ℂ)⁻¹) ∧
  (∀ X : LeviPairOrbit.{r},
    (Nat.card X.Left : ℂ) * X.leftWeight = (Nat.card X.Right : ℂ) * X.rightWeight) ∧
  ∀ {P : Type u} {I : Type v} {J : Type w} (π : I → P) (ρ : J → P),
    (∀ X : P → LeviPairOrbit.{r},
      OrbitLabels π (fun p => (X p).Left) → OrbitLabels ρ (fun p => (X p).Right) →
      OrbitRearrangement π ρ (fun p => (X p).leftWeight) (fun p => (X p).rightWeight)) ∧
    ∀ X Y : P → LeviWeylAction.{r},
      OrbitLabels π (fun p => (X p).levis.Orbit) →
      OrbitLabels ρ (fun p => (Y p).levis.Orbit) →
      (∀ p, Nonempty ((X p).relative.group ≃* (Y p).relative.group)) →
      OrbitRearrangement π ρ (fun p => (X p).ratio) (fun p => (Y p).ratio)

end Langlands.Stabilization.Geometric
