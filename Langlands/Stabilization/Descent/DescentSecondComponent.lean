import Langlands.Stabilization.Descent.DescentCentralProduct
import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-! # The second component of global descent in the adelic quotient -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Endoscopy.TwistedConjugacy Filter
open scoped RestrictedProduct

universe u v

variable {Γ S G : Type u} [Group Γ] [TopologicalSpace Γ] [Group S] [Group G]
  [MulDistribMulAction Γ S] [MulDistribMulAction Γ G] {D : CoeffComplex Γ}

/-- The local cover and the map of complexes from centres to tori at one place. -/
structure DescentPlace (P : DescentCover D S G) where
  Λ : Type u
  [grp : Group Λ]
  [top : TopologicalSpace Λ]
  T : Type u
  H : Type u
  [grpT : Group T]
  [grpH : Group H]
  [actT : MulDistribMulAction Λ T]
  [actH : MulDistribMulAction Λ H]
  E : CoeffComplex Λ
  [short : Subsingleton E.A]
  Q : DescentCover E T H
  L : DescentLocalization P Q
  base : G →* H
  act : ∀ σ x, base (L.ρ σ • x) = σ • base x
  center : ∀ z, base (P.c z) = Q.c (L.c z)
  cover : ∀ y, base (P.π y) = Q.π (L.sc y)
  F : CoeffComplex Λ
  [shortF : Subsingleton F.A]
  push : E.Map F
  K : Subgroup F.H0

attribute [instance] DescentPlace.grp DescentPlace.top DescentPlace.grpT DescentPlace.grpH
  DescentPlace.actT DescentPlace.actH DescentPlace.short DescentPlace.shortF

/-- Localization of the global torus cohomology and compatibility with
the maps from the complexes of centres. -/
structure DescentAdelic (P : DescentCover D S G) [Subsingleton D.A] (V : Type v) where
  place : V → DescentPlace P
  F : CoeffComplex Γ
  [short : Subsingleton F.A]
  push : D.Map F
  loc : ∀ v, F.H0 →* (place v).F.H0
  integral : ∀ t, ∀ᶠ v in cofinite, loc v t ∈ (place v).K
  square : ∀ v t, loc v (push.onH0 t) = (place v).push.onH0 ((place v).L.onH0 t)

namespace DescentAdelic

variable {P : DescentCover D S G} [Subsingleton D.A] {V : Type v} (A : DescentAdelic P V)

/-- Restricted product of the local torus hypercohomology groups. -/
abbrev Adeles := Πʳ v, [(A.place v).F.H0, (A.place v).K]

/-- Global classes in the restricted product. -/
def diagonal : A.F.H0 →* A.Adeles where
  toFun t := ⟨fun v => A.loc v t, A.integral t⟩
  map_one' := by
    apply RestrictedProduct.ext
    intro v
    exact map_one (A.loc v)
  map_mul' x y := by
    apply RestrictedProduct.ext
    intro v
    exact map_mul (A.loc v) x y

/-- The second group in the definition of the descent quotient. -/
abbrev Q₂ := A.Adeles ⧸ A.diagonal.range

/-- Chosen lifts and local central pairs with restricted support.
`g` is the fixed quotient of the two decomposed elements. -/
structure Choice where
  z : D.C
  y : S
  w : ∀ v, (A.place v).E.C
  i : ∀ v, (A.place v).T
  k : ∀ v, (A.place v).T
  g : ∀ v, fixedGroup (A.place v).Λ (A.place v).H
  r : ∀ v, (A.place v).E.cycles
  factor : ∀ v, (A.place v).Q.c ((A.place v).L.c z) *
    (A.place v).Q.π ((A.place v).L.sc y) =
    (A.place v).Q.c (w v) * (A.place v).Q.π (i v * k v) * (g v).val
  pair : ∀ v, (A.place v).Q.IsPair ((A.place v).L.c z) (w v)
    ((A.place v).L.sc y) (i v * k v) (r v)
  central : ∀ v σ, boundary (A.place v).Λ (k v) σ ∈ Subgroup.center (A.place v).T
  integral : ∀ᶠ v in cofinite, (A.place v).push.onH0
    ((A.place v).E.classOf (r v)) ∈ (A.place v).K

namespace Choice

variable {A} (a : A.Choice)

def value : A.Adeles :=
  ⟨fun v => (A.place v).push.onH0 ((A.place v).E.classOf (a.r v)), a.integral⟩

def second : A.Q₂ := QuotientGroup.mk' A.diagonal.range a.value

/-- The multiplication of the underlying cocycles and of their local lifts. -/
def Product (b c : A.Choice) : Prop :=
  (∀ σ, boundary Γ (P.c a.z * P.π a.y) σ * boundary Γ (P.c b.z * P.π b.y) σ =
    boundary Γ (P.c c.z * P.π c.y) σ) ∧
  (∀ σ τ, Commute (boundary Γ a.y σ) (boundary Γ b.y τ)) ∧
  (∀ v σ, Commute (a.i v) (boundary (A.place v).Λ (b.i v) σ)) ∧
  (∀ v, c.w v = a.w v * b.w v) ∧
  (∀ v, c.i v = a.i v * b.i v) ∧
  (∀ v, c.k v = b.k v * a.k v)

end Choice

end DescentAdelic

/-- Independence modulo global classes and multiplicativity of the second component. -/
def DescentSecondComponentStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (D : CoeffComplex Γ) [Subsingleton D.A]
    (S G : Type u) [Group S] [Group G] [MulDistribMulAction Γ S] [MulDistribMulAction Γ G]
    (P : DescentCover D S G) (V : Type v) (A : DescentAdelic P V),
    (∀ (a b : A.Choice) (g : fixedGroup Γ G)
      (h : ∀ v, fixedGroup (A.place v).Λ (A.place v).T),
      (∀ v, (a.g v).val = (b.g v).val * (A.place v).Q.π (h v).val *
        (A.place v).base g.val) → a.second = b.second) ∧
    ∀ a b c : A.Choice, a.Product b c → a.second * b.second = c.second

end Langlands.Stabilization.Descent
