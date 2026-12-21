import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Splitting of the unramified weighted orbital integrals over sets of places

J. Arthur, *A stable trace formula I. General expansions* (2002), §8, pp. 106–107, reduces the
identity (8.2) to a single place by splitting formulas for both of its sides. This module
records the data of that reduction for a fixed Levi subgroup `M` and a fixed elliptic
endoscopic datum `M'` of `M`, and states the reduction.
-/

noncomputable section

universe u v w

namespace Langlands.Stabilization.Geometric

/-- Data for the reduction of (8.2) to one place (STF I, §8, pp. 106–107), for a fixed Levi
subgroup `M` and a fixed elliptic endoscopic datum `M'` of `M`.

The sets attached to a finite set `F` of places are Cartesian products over the places in `F`,
and the transfer factors decompose accordingly. -/
structure UnramifiedLeviSplitting where
  /-- The places, those of `S ∖ V` in the application. -/
  Place : Type u
  [decEq : DecidableEq Place]
  /-- The Levi subgroups `L ∈ 𝓛(M)` containing `M`, the ambient group `G` among them. -/
  Levi : Type v
  [fintype : Fintype Levi]
  /-- The bounded classes `K(M_F)` on a finite set `F` of places. -/
  classes : Finset Place → Type w
  /-- The bounded elements `L((M')_F)` of the endoscopic datum on `F`. -/
  endoClasses : Finset Place → Type w
  /-- The product `k₁k₂` of classes on disjoint sets `F₁`, `F₂` with union `F`. -/
  mul : ∀ {F₁ F₂ F : Finset Place}, Disjoint F₁ F₂ → F₁ ∪ F₂ = F →
    classes F₁ → classes F₂ → classes F
  mul_bijective : ∀ {F₁ F₂ F : Finset Place} (hd : Disjoint F₁ F₂) (hu : F₁ ∪ F₂ = F),
    Function.Bijective fun x : classes F₁ × classes F₂ => mul hd hu x.1 x.2
  /-- The product `ℓ'₁ℓ'₂` of endoscopic elements on disjoint sets `F₁`, `F₂` with union `F`. -/
  endoMul : ∀ {F₁ F₂ F : Finset Place}, Disjoint F₁ F₂ → F₁ ∪ F₂ = F →
    endoClasses F₁ → endoClasses F₂ → endoClasses F
  endoMul_surjective : ∀ {F₁ F₂ F : Finset Place} (hd : Disjoint F₁ F₂) (hu : F₁ ∪ F₂ = F),
    Function.Surjective fun x : endoClasses F₁ × endoClasses F₂ => endoMul hd hu x.1 x.2
  /-- The transfer factor `Δ_{K∩M}(ℓ, k)`, where `ℓ ∈ L^E(M_F)` is the image of `ℓ'`. -/
  transferFactor : ∀ F : Finset Place, endoClasses F → classes F → ℂ
  /-- For fixed `ℓ'` the transfer factor vanishes at all but finitely many `k`. -/
  transferFactor_finite : ∀ (F : Finset Place) (l : endoClasses F),
    (Function.support (transferFactor F l)).Finite
  /-- The transfer factor is the product of the factors on `F₁` and `F₂`. -/
  transferFactor_mul : ∀ {F₁ F₂ F : Finset Place} (hd : Disjoint F₁ F₂) (hu : F₁ ∪ F₂ = F)
    (l₁ : endoClasses F₁) (l₂ : endoClasses F₂) (k₁ : classes F₁) (k₂ : classes F₂),
    transferFactor F (endoMul hd hu l₁ l₂) (mul hd hu k₁ k₂) =
      transferFactor F₁ l₁ k₁ * transferFactor F₂ l₂ k₂
  /-- The weighted orbital integral `r^L_M(k) = J_M(k, u)` of the unit for the ambient
  group `L`. -/
  weighted : Levi → ∀ F : Finset Place, classes F → ℂ
  /-- The endoscopic expression `r^{L,E}_M(ℓ') = Σ_{L' ∈ 𝓔_{M'}(L)} ι_{M'}(L, L') s^{L̃'}_{M̃'}(ℓ')`
  for the ambient group `L`. -/
  endoscopic : Levi → ∀ F : Finset Place, endoClasses F → ℂ
  /-- The splitting coefficient `d^L_M(L₁, L₂)`. -/
  splitting : Levi → Levi → Levi → ℂ

namespace UnramifiedLeviSplitting

variable (X : UnramifiedLeviSplitting.{u,v,w})

attribute [instance] UnramifiedLeviSplitting.decEq UnramifiedLeviSplitting.fintype

/-- The function `r^L_M(ℓ) = Σ_k Δ_{K∩M}(ℓ, k) r^L_M(k)` of (8.1), at the image `ℓ` of `ℓ'`. -/
def transferred (L : X.Levi) (F : Finset X.Place) (l : X.endoClasses F) : ℂ :=
  ∑ᶠ k, X.transferFactor F l k * X.weighted L F k

/-- The splitting formula for weighted orbital integrals of the unit ([A7, Corollary 7.4]):
`r^L_M(k₁k₂) = Σ_{L₁, L₂} d^L_M(L₁, L₂) r^{L₁}_M(k₁) r^{L₂}_M(k₂)`. -/
def WeightedSplits : Prop :=
  ∀ (L : X.Levi) {F₁ F₂ F : Finset X.Place} (hd : Disjoint F₁ F₂) (hu : F₁ ∪ F₂ = F)
    (k₁ : X.classes F₁) (k₂ : X.classes F₂),
    X.weighted L F (X.mul hd hu k₁ k₂) =
      ∑ L₁, ∑ L₂, X.splitting L L₁ L₂ * X.weighted L₁ F₁ k₁ * X.weighted L₂ F₂ k₂

/-- The splitting formula for the endoscopic expressions (STF I, p. 106, a variant of
[A13, Theorem 6.1]):
`r^{L,E}_M(ℓ'₁ℓ'₂) = Σ_{L₁, L₂} d^L_M(L₁, L₂) r^{L₁,E}_M(ℓ'₁) r^{L₂,E}_M(ℓ'₂)`. -/
def EndoscopicSplits : Prop :=
  ∀ (L : X.Levi) {F₁ F₂ F : Finset X.Place} (hd : Disjoint F₁ F₂) (hu : F₁ ∪ F₂ = F)
    (l₁ : X.endoClasses F₁) (l₂ : X.endoClasses F₂),
    X.endoscopic L F (X.endoMul hd hu l₁ l₂) =
      ∑ L₁, ∑ L₂, X.splitting L L₁ L₂ * X.endoscopic L₁ F₁ l₁ * X.endoscopic L₂ F₂ l₂

/-- The identity (8.2) `r^L_M(ℓ) = r^{L,E}_M(ℓ')` for the ambient group `L` on the set `F`. -/
def Identity (L : X.Levi) (F : Finset X.Place) : Prop :=
  ∀ l : X.endoClasses F, X.transferred L F l = X.endoscopic L F l

/-- The local inputs at one place `p` for the ambient group `L` (STF I, §5, pp. 68–69, and §8,
p. 107). -/
structure SingleInputs (L : X.Levi) (p : X.Place) where
  /-- The strongly `G`-regular elements of `L((M')_p)` to which the germ expansions and
  descent formulas of [A14] reduce the identity. -/
  regular : X.endoClasses {p} → Prop
  /-- The datum `M'` ramifies at `p`. -/
  ramified : Prop
  /-- The germ expansions and descent formulas of [A14]: (8.2) at `p` follows from (8.2) at the
  strongly `G`-regular elements. -/
  germ : (∀ l, regular l → X.transferred L {p} l = X.endoscopic L {p} l) → X.Identity L {p}
  /-- The generalized fundamental lemma (Conjecture 5.1, the identity of (5.1) and (5.2)) at
  the strongly `G`-regular elements, for `M'` unramified at `p`. -/
  fundamental : ¬ ramified → ∀ l, regular l → X.transferred L {p} l = X.endoscopic L {p} l
  /-- For `M'` ramified at `p` every function `s^{L̃'}_{M̃'}` in the endoscopic expression
  vanishes, so the endoscopic expression vanishes. -/
  endoscopic_eq_zero : ramified → ∀ l, X.endoscopic L {p} l = 0
  /-- For `M'` ramified at `p`, the action `k ↦ k^θ` on classes of the automorphism
  `θ = Int(g₁)` of [K3, p. 389], with `g₁` normalizing `M_p` and `K_p`. -/
  twist : ramified → X.classes {p} ≃ X.classes {p}
  /-- The symmetry of `J_M` under `θ` ([A11, Lemma 3.3]). -/
  weighted_twist : ∀ (h : ramified) (k : X.classes {p}),
    X.weighted L {p} (twist h k) = X.weighted L {p} k
  /-- At a strongly `G`-regular element the transfer factor changes under `θ` by a complex
  number `λ(c) ≠ 1` ([K3, p. 389]). -/
  factor_twist : ∀ (h : ramified) (l : X.endoClasses {p}), regular l →
    ∃ c : ℂ, c ≠ 1 ∧ ∀ k, X.transferFactor {p} l (twist h k) = c * X.transferFactor {p} l k

end UnramifiedLeviSplitting

/-- The identity (8.2) at one place, from the local inputs (STF I, §8, p. 107). -/
def UnramifiedLeviSingleStatement : Prop :=
  ∀ (X : UnramifiedLeviSplitting.{u,v,w}) (L : X.Levi) (p : X.Place),
    X.SingleInputs L p → X.Identity L {p}

/-- The reduction of (8.2) to one place (STF I, §8, pp. 106–107).

1. The splitting formula for weighted orbital integrals of the unit, together with the product
   formula for transfer factors, gives the splitting formula
   `r^L_M(ℓ₁ℓ₂) = Σ_{L₁, L₂} d^L_M(L₁, L₂) r^{L₁}_M(ℓ₁) r^{L₂}_M(ℓ₂)` for the functions (8.1).
2. Suppose, in addition, that the endoscopic expressions split with the same coefficients, and
   that (8.2) holds for every `L` at every single place. Then (8.2) holds for every `L` on every
   nonempty finite set of places. -/
def UnramifiedLeviSplittingStatement : Prop :=
  ∀ X : UnramifiedLeviSplitting.{u,v,w}, X.WeightedSplits →
    (∀ (L : X.Levi) {F₁ F₂ F : Finset X.Place} (hd : Disjoint F₁ F₂) (hu : F₁ ∪ F₂ = F)
      (l₁ : X.endoClasses F₁) (l₂ : X.endoClasses F₂),
      X.transferred L F (X.endoMul hd hu l₁ l₂) =
        ∑ L₁, ∑ L₂, X.splitting L L₁ L₂ * X.transferred L₁ F₁ l₁ * X.transferred L₂ F₂ l₂) ∧
    (X.EndoscopicSplits → (∀ (L : X.Levi) (p : X.Place), X.Identity L {p}) →
      ∀ (L : X.Levi) (F : Finset X.Place), F.Nonempty → X.Identity L F)

/-- The identity (8.2) on every nonempty finite set of places, from the splitting formulas and
the local inputs at each place (STF I, §8, pp. 106–107). -/
def UnramifiedLeviReductionStatement : Prop :=
  UnramifiedLeviSingleStatement.{u,v,w} ∧ UnramifiedLeviSplittingStatement.{u,v,w}

end Langlands.Stabilization.Geometric
