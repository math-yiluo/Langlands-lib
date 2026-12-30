import Langlands.Stabilization.Descent.CoveringLeviRatio
import Langlands.Stabilization.Descent.DescentCover

/-! # Levi induction for the unipotent covering comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Endoscopy.Weighted.OrbitalGerm
open GeometricCoefficients (Input)
open scoped Classical CategoryTheory.MonObj

universe u v w

namespace CoveringUnipotent

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A U : Type} [Group A] [Fintype A] [Fintype U]

/-- A system of global rational coefficients marked at the identity. -/
structure Level (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) where
  input : Input F V
  params : input.Parameters
  point : input.Point
  one : point.val = 1

def Level.unip (B : Level F V) : Dist B.input.ordinary :=
  B.params.invariant (B.params.chi ⟨_, Set.mem_range_self B.point⟩)

/-- The levels upstairs vary with the representative away from `V`.
The two scalars are modified Tamagawa numbers. -/
structure Pair (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (A : Type) where
  base : Level F V
  sc : A → Level F V
  pull : ∀ a, base.input.ordinary.Q →ₗ[ℂ] (sc a).input.ordinary.Q
  t : ℝ
  ts : ℝ

namespace Pair

variable (D : Pair F V A)

abbrev down := D.base.input.ordinary
abbrev up [One A] := (D.sc 1).input.ordinary

def push (ψ : A → ℂˣ) : Dist D.down :=
  (Nat.card A : ℂ)⁻¹ • ∑ a, (ψ a : ℂ) • (D.pull a).dualMap (D.sc a).unip

def Compared (ψ : A → ℂˣ) : Prop :=
  (D.t : ℂ)⁻¹ • D.base.unip = (D.ts : ℂ)⁻¹ • D.push ψ

end Pair

/-- Local pullback on a neighborhood and the identification of upstairs
test quotients at `V` when only the outside level changes. -/
structure Chart (D : Pair F V A) (χ : U → ℂˣ) where
  change : ∀ a, D.up.Q ≃ₗ[ℂ] (D.sc a).input.ordinary.Q
  agree : ∀ a f, change a (D.pull 1 f) = D.pull a f
  near : Submodule ℂ D.down.Test
  translate : U → near → D.up.Q
  local_eq : ∀ f : near, D.pull 1 (D.down.classOf f) =
    (Nat.card U : ℂ)⁻¹ • ∑ u, (χ u : ℂ) • translate u f
  above : Submodule ℂ (Dist D.up)
  below : Submodule ℂ (Dist D.down)
  above_mem : ∀ a, (change a).toLinearMap.dualMap (D.sc a).unip ∈ above
  below_mem : D.base.unip ∈ below
  preserves : ∀ d ∈ above, (D.pull 1).dualMap d ∈ below
  separates : ∀ d ∈ below, (∀ f : near, d (D.down.classOf f) = 0) → d = 0

namespace Chart

variable {D : Pair F V A} {χ : U → ℂˣ} (C : Chart D χ)

def atLevel (a : A) : Dist D.up := (C.change a).toLinearMap.dualMap (D.sc a).unip

def outside (ψ : A → ℂˣ) : Dist D.up :=
  (Nat.card A : ℂ)⁻¹ • ∑ a, (ψ a : ℂ) • C.atLevel a

end Chart

/-- The common Levi list for the two expansions, with a strict rank drop
on each proper term. `J` and `Js` are the unipotent trace distributions.
The weighted orbital terms may depend on the raw test, even with fixed
class in the invariant quotient. -/
structure Expansion (F : Type) [Field F] [NumberField F] (V : Finset (Place F))
    (A U : Type) [Group A] [Fintype U] (χ : U → ℂˣ) where
  I : Type
  D : I → Pair F V A
  C : ∀ i, Chart (D i) χ
  rank : I → ℕ
  proper : I → Type
  [fin : ∀ i, Fintype (proper i)]
  child : ∀ i, proper i → I
  lt : ∀ i j, rank (child i j) < rank i
  weyl : I → Type
  [grp : ∀ i, Group (weyl i)]
  [finite : ∀ i, Finite (weyl i)]
  J : ∀ i, (C i).near → ℂ
  Js : ∀ i, (C i).near → U → A → ℂ
  weighted : ∀ i (j : proper i), (C i).near → Dist (D (child i j)).down →ₗ[ℂ] ℂ
  weightedStar : ∀ i (j : proper i), (C i).near → U → Dist (D (child i j)).up →ₗ[ℂ] ℂ

namespace Expansion

attribute [instance] fin grp finite
variable {χ : U → ℂˣ} (X : Expansion F V A U χ)

def weight (i : X.I) (j : X.proper i) : ℂ :=
  Nat.card (X.weyl (X.child i j)) * (Nat.card (X.weyl i) : ℂ)⁻¹

/-- The two instances of VI.2.2(1), the second evaluated at the translated
test and outside level. The ambient Weyl ratio is one. -/
def Expands : Prop :=
  ∀ i (f : (X.C i).near),
    X.J i f = (X.D i).base.unip ((X.D i).down.classOf f) +
      ∑ j, X.weight i j * X.weighted i j f (X.D (X.child i j)).base.unip ∧
    ∀ u a, X.Js i f u a = (X.C i).atLevel a ((X.C i).translate u f) +
      ∑ j, X.weight i j * X.weightedStar i j f u ((X.C (X.child i j)).atLevel a)

/-- VII.4.4(4) after writing `U_S` as the inside and outside product. -/
def Traces (ψ : A → ℂˣ) : Prop :=
  ∀ i (f : (X.C i).near),
    ((X.D i).t : ℂ)⁻¹ * X.J i f =
      ((X.D i).ts : ℂ)⁻¹ * ((Nat.card (U × A) : ℂ)⁻¹ *
        ∑ p : U × A, (χ p.1 : ℂ) * (ψ p.2 : ℂ) * X.Js i f p.1 p.2)

/-- Local compatibility (6) on the subspace of unipotent distributions
of each proper Levi and the character square for the two measure ratios. -/
def Compatible : Prop :=
  ∀ i (j : X.proper i),
    let k := X.child i j
    CoveringLeviRatio.Measures F (X.D i).t (X.D k).t (X.D i).ts (X.D k).ts ∧
    ∀ (f : (X.C i).near) (d : Dist (X.D k).up), d ∈ (X.C k).above →
      X.weighted i j f (((X.D k).pull 1).dualMap d) =
        (Nat.card U : ℂ)⁻¹ * ∑ u, (χ u : ℂ) * X.weightedStar i j f u d

end Expansion

open DescentAssembly
variable {P : DescentPlaces F} {R : Finset P.D.Y} {Y : Family.{u,v} P V R}

def centralizer (Z : Family.Cover.{w,u,v} Y) (W : Finset (Place F)) (d : R) :
    Pair F V (Y.U W d) where
  base := ⟨Z.base d, Z.params d, Z.point d, Z.one d⟩
  sc a := ⟨(Z.sc W d a).input, (Z.sc W d a).params.data (Z.sc W d a).i,
    (Z.sc W d a).source.point, (Z.sc W d a).source.one⟩
  pull := Z.pull W d
  t := (Y.m d).τ * (ZLattice.covolume (Y.m d).lattice (Y.m d).μ)⁻¹
  ts := 1

def Presented (Z : Family.Cover.{w,u,v} Y) (W : Finset (Place F)) (d : R) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (χ : B → ℂˣ)
    (X : Expansion F V (Y.U W d) B χ) (i : X.I),
    X.D i = centralizer Z W d ∧ X.Expands ∧
    X.Traces (fun a => Y.ω (Y.s W d a)) ∧ X.Compatible

end CoveringUnipotent

open CoveringUnipotent DescentAssembly

/-- MW VII.4.3 and its use in VII.8.3, conditional on the unipotent
trace and geometric inputs in VII.4.4. -/
def CoveringUnipotentStatement : Prop :=
  CoveringLeviRatioStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)},
    (∀ {A U : Type} [Group A] [Fintype A] [Fintype U] [Nonempty U] {χ : U → ℂˣ}
      (X : CoveringUnipotent.Expansion F V A U χ) (ψ : A → ℂˣ),
      X.Expands → X.Traces ψ → X.Compatible → ∀ i, (X.D i).Compared ψ) ∧
    ∀ {P : DescentPlaces F} {R : Finset P.D.Y} {Y : Family.{u,v} P V R}
      (Z : Family.Cover.{w,u,v} Y) (W : Finset (Place F)) (d : R),
      Presented Z W d → Z.Comparison W d

end Langlands.Stabilization.Descent
