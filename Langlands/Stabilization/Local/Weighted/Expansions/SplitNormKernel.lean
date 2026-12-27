import Langlands.GroupScheme.Torus.SplitPointTopology

/-! # Coordinates on products of norm blocks after splitting -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme GroupScheme.splitTorus
open scoped CategoryTheory.MonObj

universe u

namespace SplitNorm

variable {J : Type u} {I M : Type} {S : J → M → Type u}

/-- Free coordinates after eliminating one block coordinate for each `i`
and one embedding coordinate for each norm row. -/
abbrev Free (I : Type) (j₀ : J) (e : ∀ j m, S j m) :=
  ({j : J // j ≠ j₀} × I) ⊕ (Σ j, Σ m, {s : S j m // s ≠ e j m})

variable [Fintype J] [∀ j m, Fintype (S j m)] {T A : Type u} [CommGroup T] [CommGroup A]

/-- The two sets of product equations after splitting. -/
def solutions (S : J → M → Type u) [∀ j m, Fintype (S j m)] (i : T →* (I → A))
    (φ : (I → A) →* (M → A)) : Subgroup (T × (J → I → A) × (∀ j m, S j m → A)) where
  carrier := {w | i w.1 = ∏ j, w.2.1 j ∧ ∀ j m, φ (w.2.1 j) m = ∏ s, w.2.2 j m s}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    constructor
    · change i (a.1 * b.1) = ∏ j, a.2.1 j * b.2.1 j
      rw [map_mul, ha, hb, Finset.prod_mul_distrib]
    · intro j m
      change φ (a.2.1 j * b.2.1 j) m = ∏ s, a.2.2 j m s * b.2.2 j m s
      rw [map_mul, Pi.mul_apply, ha', hb', Finset.prod_mul_distrib]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    constructor
    · change i a.1⁻¹ = ∏ j, (a.2.1 j)⁻¹
      rw [map_inv, ha, Finset.prod_inv_distrib]
    · intro j m
      change φ (a.2.1 j)⁻¹ m = ∏ s, (a.2.2 j m s)⁻¹
      rw [map_inv, Pi.inv_apply, ha', Finset.prod_inv_distrib]

variable {i : T →* (I → A)} {φ : (I → A) →* (M → A)}

/-- Coordinate projection to the base group. -/
def base (S : J → M → Type u) [∀ j m, Fintype (S j m)] (i : T →* (I → A))
    (φ : (I → A) →* (M → A)) : solutions S i φ →* T :=
  (MonoidHom.fst _ _).comp (solutions S i φ).subtype

/-- Restrict to the free coordinates. -/
def free (j₀ : J) (e : ∀ j m, S j m) : solutions S i φ →* (Free I j₀ e → A) where
  toFun w := Sum.elim (fun p => w.val.2.1 p.1 p.2) (fun p => w.val.2.2 p.1 p.2.1 p.2.2)
  map_one' := by funext p; cases p <;> rfl
  map_mul' _ _ := by funext p; cases p <;> rfl

end SplitNorm

open SplitNorm

/-- The projection is split after passage to split coordinates. The same
connected split torus represents the kernel in all coefficient algebras. -/
def SplitNormKernelStatement : Prop :=
  ∀ {I M : Type} [Fintype I] [Fintype M] {J : Type u} [Fintype J]
    (S : J → M → Type u) [∀ j m, Fintype (S j m)] (j₀ : J) (e : ∀ j m, S j m)
    (k : Type u) [Field k],
    Finite (Free I j₀ e) ∧
    ConnectedSpace (laurentGroupScheme (Free I j₀ e) (CommRingCat.of k)).X.left ∧
    ∀ (R : CommAlgCat.{u} (CommRingCat.of k)) {T : Type u} [CommGroup T]
      (i : T →* (I → Rˣ)) (φ : (I → Rˣ) →* (M → Rˣ)),
      Function.Surjective (base S i φ) ∧
      ∃ E : solutions S i φ ≃* T × (laurentGroupScheme (Free I j₀ e)
          (CommRingCat.of k)).affinePoints R,
        (∀ w, (E w).1 = base S i φ w) ∧
        (∀ w, laurentAffinePointsEquiv (Free I j₀ e) (CommRingCat.of k) R (E w).2 = free j₀ e w)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.SplitNormKernelStatement
