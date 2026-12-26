import Langlands.Endoscopy.Weighted.LeadingAbsolute
import Langlands.GroupScheme.Lie.FieldAlgebraLie

/-! # Root elements and the Iwasawa decomposition of a chart at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F

/-- A vector of the geometric Lie algebra has weight `wt` in the chart coordinates: its toral
coordinates vanish unless `wt = 0`, and its coordinate on a root vanishes unless that root
is `wt`. -/
def Chart.HasWeight (C : Chart R P) (wt : D.X) (X : Additive (lieKernel C.G Ω)) : Prop :=
  (wt ≠ 0 → (C.expand.symm X).1 = 0) ∧ ∀ b : R, D.datum.root b ≠ wt → (C.expand.symm X).2 b = 0

/-- Root elements of a chart: for every root `a` a homomorphism `s ↦ x_a(s)` from the
additive group of the separable closure to the geometric points, whose adjoint action is the
polynomial `∑ₙ sⁿ Dₐ,ₙ` in `s`, with `Dₐ,ₙ = 0` for `n` above a degree bound `N`. The
coefficient `Dₐ,₀` is the identity, `Dₐ,₁` is the bracket with the chart root vector of `a`,
each `Dₐ,ₙ` raises weights by `n` times the root of `a`, and each `Dₐ,ₙ` maps vectors with
integral chart coordinates to vectors with integral chart coordinates. Only the adjoint action
of `x_a(s)` is constrained, so `x_a(s)` is determined at most up to the kernel of the adjoint
action. -/
structure Chart.RootElements (C : Chart R P) where
  /-- The root element `x_a(s)`. -/
  elem : R → Multiplicative Ω →* GeometricLie.Points Ω C.G
  /-- The coefficient `Dₐ,ₙ` of `sⁿ` in the adjoint action of `x_a(s)`. -/
  coeff : R → ℕ → Module.End Ω (Additive (lieKernel C.G Ω))
  /-- A bound `N` for the degree of the adjoint action in `s`. -/
  degree : ℕ
  expansion (a : R) (s : Ω) (X : Additive (lieKernel C.G Ω)) :
    adjoint C.G Ω (elem a (Multiplicative.ofAdd s)) X =
      ∑ n ∈ Finset.range (degree + 1), s ^ n • coeff a n X
  coeff_eq_zero (a : R) (n : ℕ) : degree < n → coeff a n = 0
  coeff_zero (a : R) : coeff a 0 = 1
  coeff_one (a : R) (X : Additive (lieKernel C.G Ω)) : coeff a 1 X = ⁅C.root a, X⁆
  weight (a : R) (n : ℕ) {wt : D.X} {X : Additive (lieKernel C.G Ω)} :
    C.HasWeight wt X → C.HasWeight (wt + n • D.datum.root a) (coeff a n X)
  integral (a : R) (n : ℕ) {X : Additive (lieKernel C.G Ω)} :
    C.splitBound 0 0 X → C.splitBound 0 0 (coeff a n X)

/-- The Iwasawa decomposition at the origin for the root elements: for every linear form `θ`
on the characters that vanishes on no root and every enumeration without repetition of the
roots on which `θ` is positive, every geometric point is a torus point, times the ordered
product of root elements along the enumeration, times an element of the stabilizer of the
Lie bounds at the origin. -/
def Chart.RootElements.Iwasawa {C : Chart R P} (e : C.RootElements) : Prop :=
  ∀ θ : D.X →ₗ[ℤ] ℤ, (∀ a : R, θ (D.datum.root a) ≠ 0) →
    ∀ l : List R, l.Nodup → (∀ a : R, a ∈ l ↔ 0 < θ (D.datum.root a)) →
    ∀ g : GeometricLie.Points Ω C.G,
      ∃ (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp Ω) (s : R → Ω),
        ∃ c ∈ C.splitStabilizer 0,
          g = C.point h * (l.map fun a => e.elem a (Multiplicative.ofAdd (s a))).prod * c

/-- **Iwasawa decomposition of a chart at the origin.** A chart whose root vectors are
produced from its pinning by Weyl words has root elements for which every geometric point is
a torus point times an ordered product of positive root elements times an element of the
stabilizer of the Lie bounds at the origin. -/
def OriginIwasawaStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    (C : Chart R P) (W : Words R), C.FromWords W → ∃ e : C.RootElements, e.Iwasawa

end Langlands.Endoscopy.Weighted.Facet
