import Langlands.Stabilization.Geometric.UnipotentSystemFlags

/-! # Coordinates for occurrences in the Levi rearrangement -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r t s

namespace Langlands.Stabilization.Geometric

namespace FlagOrbits

variable {B : Type t} {J : B → Type s} {X : Type v} (e : (Σ b, J b) ↪ X)

/-- The first coordinate on the range of an injective parametrization. -/
def index (x : X) : Option B :=
  (Function.partialInv e x).map Sigma.fst

theorem index_apply (b : B) (j : J b) : index e (e ⟨b,j⟩) = some b := by
  rw [index, Function.partialInv_left e.injective]
  rfl

theorem index_eq_some {x : X} {b : B} :
    index e x = some b ↔ ∃ j : J b, e ⟨b,j⟩ = x := by
  constructor
  · intro h
    obtain ⟨⟨a,j⟩,hj,ha⟩ := Option.map_eq_some_iff.mp h
    change a = b at ha
    subst a
    exact ⟨j, (e.injective.isPartialInv _ _).mp hj⟩
  · rintro ⟨j,rfl⟩
    exact index_apply e b j

theorem index_eq_none {x : X} :
    index e x = none ↔ x ∉ Set.range e := by
  constructor
  · rintro h ⟨⟨b,j⟩,rfl⟩
    rw [index_apply] at h
    contradiction
  · intro h
    cases he : index e x with
    | none => rfl
    | some b =>
      obtain ⟨j,hj⟩ := (index_eq_some e).mp he
      exact (h ⟨⟨b,j⟩,hj⟩).elim

def indexFibre (b : B) : J b ≃ {x // index e x = some b} :=
  Equiv.ofBijective (fun j => ⟨e ⟨b,j⟩, index_apply e b j⟩) (by
    constructor
    · intro i j h
      exact eq_of_heq (Sigma.mk.inj (e.injective (congrArg Subtype.val h))).2
    · rintro ⟨x,hx⟩
      obtain ⟨j,rfl⟩ := (index_eq_some e).mp hx
      exact ⟨j,rfl⟩)

end FlagOrbits

def MarkedAction.base (M : MarkedAction) : M.Orbit := ⟨M.point, MulAction.mem_orbit_self _⟩

/-- The three rational factors before passage to the complex sum. -/
def LeviPairOrbit.scalars (P : LeviPairOrbit) : P.Scalars where
  group := P.kernelRatio / P.centerG / Nat.card P.outer.group
  levi := P.kernelRatio / P.centerR / Nat.card P.restrict.ker
  ext := (P.centerR : ℚ) / P.centerG
  group_eq := by simp [groupCoefficient]
  levi_eq := by simp [leviCoefficient]
  ext_eq := by simp [extensionCoefficient]

/-- A class of Levi data with transported labels has a marked inner Levi,
a marked relative datum, and a family of orbits of extensions. -/
structure LeviOrbitFamily where
  Class : Type t
  finite : Fintype Class
  Label : Class → Type t
  label : ∀ b, Label b
  Over : Class → Type t
  overFinite : ∀ b, Fintype (Over b)
  inner : Class → LeviWeylAction.{u}
  ambient : Class → LeviWeylAction.{u}
  relative : ∀ b, (inner b).relative.group ≃* (ambient b).relative.group
  pair : ∀ b, Over b → LeviPairOrbit.{u}
  common : ∀ b g, (pair b g).ambient = ambient b

namespace LeviOrbitFamily

variable (D : LeviOrbitFamily.{u,t})

abbrev Product (b : D.Class) :=
  D.Label b × (D.inner b).levis.Orbit × (D.ambient b).relative.Orbit

abbrev Extension := Σ b, D.Over b

abbrev Flag (z : D.Extension) := D.Label z.1 × (D.pair z.1 z.2).Left

def productBase (b : D.Class) : D.Product b :=
  ⟨D.label b, (D.inner b).levis.base, (D.ambient b).relative.base⟩

def flagBase (z : D.Extension) : D.Flag z :=
  ⟨D.label z.1, (D.pair z.1 z.2).outer.base, (D.pair z.1 z.2).prime.levis.base⟩

/-- The two parametrizations need only include the occurrences to be
matched. Occurrences outside their ranges have index `none`. -/
def orbits {X : Type t} {Y : Type v}
    (f : (Σ b, D.Product b) ↪ X) (k : (Σ z, D.Flag z) ↪ Y) : FlagOrbits X Y where
  Orbit := D.Class
  finite := D.finite
  Over := D.Over
  overFinite := D.overFinite
  iota b g := (Nat.card (D.pair b g).extensions.Orbit : ℚ) * (D.pair b g).scalars.ext
  orbit := FlagOrbits.index f
  flag := FlagOrbits.index k
  rep b := f ⟨b,D.productBase b⟩
  lift z := k ⟨z,D.flagBase z⟩
  orbit_rep _ := FlagOrbits.index_apply _ _ _
  flag_lift _ := FlagOrbits.index_apply _ _ _

open CoefficientCase CoefficientCase.IdentityAuxiliaries

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S}
    (E : LeviOrbitFamily.{u,max u r})
    (f : (Σ b, E.Product b) ↪ R.Q.Term)
    (k : (Σ z, E.Flag z) ↪ H.Flag R K)

/-- The pointwise order and weight identities in the two parametrizations. -/
structure Weights : Prop where
  prime : ∀ z j, H.flagOrders R K (k ⟨z,j⟩) = (E.pair z.1 z.2).prime.orders
  original : ∀ b i, R.orders (f ⟨b,i⟩) = (E.inner b).orders
  group : ∀ z j, (H.groupWeight R K (k ⟨z,j⟩) : ℂ) = (E.pair z.1 z.2).groupCoefficient
  levi : ∀ b g i, R.endoscopicWeight (f ⟨b,i⟩) = (E.pair b g).leviCoefficient

/-- Recover both multiplicities with the same number of transported labels. -/
def counts (W : Weights E f k) (b : E.Class) (g : E.Over b) :
    FibreCounts (H := H) (R := R) (K := K) (E.orbits f k) b g where
  pair := E.pair b g
  inner := E.inner b
  relative := by rw [E.common]; exact E.relative b
  copies := Nat.card (E.Label b)
  flags := by
    refine (Nat.card_congr (FlagOrbits.indexFibre k ⟨b,g⟩).symm).trans ?_
    rw [Flag, LeviPairOrbit.Left, Nat.card_prod, Nat.card_prod]
  products := by
    refine (Nat.card_congr (FlagOrbits.indexFibre f b).symm).trans ?_
    rw [Product, Nat.card_prod, Nat.card_prod, E.common]
  c := (E.pair b g).scalars
  prime := by
    intro y hy
    obtain ⟨j,rfl⟩ := (FlagOrbits.index_eq_some k (x := y) (b := ⟨b,g⟩)).mp hy
    exact W.prime ⟨b,g⟩ j
  original := by
    intro x hx
    obtain ⟨i,rfl⟩ := (FlagOrbits.index_eq_some f (x := x) (b := b)).mp hx
    exact W.original b i
  group := by
    intro y hy
    obtain ⟨j,rfl⟩ := (FlagOrbits.index_eq_some k (x := y) (b := ⟨b,g⟩)).mp hy
    exact Rat.cast_injective (α := ℂ) ((W.group ⟨b,g⟩ j).trans (E.pair b g).scalars.group_eq.symm)
  levi := by
    intro x hx
    obtain ⟨i,rfl⟩ := (FlagOrbits.index_eq_some f (x := x) (b := b)).mp hx
    exact (W.levi b g i).trans (E.pair b g).scalars.levi_eq.symm
  extensions := rfl

end LeviOrbitFamily
end Langlands.Stabilization.Geometric
