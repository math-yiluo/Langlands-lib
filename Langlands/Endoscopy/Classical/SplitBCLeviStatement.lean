import Langlands.Endoscopy.Classical.SplitBCJacquetCell
import Langlands.Endoscopy.Classical.EvenOrthogonalParabolic

/-! # Flag stabilizers and Levi products for p-adic `Sp_{2n}` and `SO_{2n+1}`

For a set of cuts `c`, the subgroup `P` of `standardParabolic F c` is the stabilizer of the
isotropic flag `flag b n F k`, `k ∈ c.ends`, and its Levi subgroup `M` is the product of the
general linear groups `GL_{width k}`, `k ∈ c.ends`, and the group of the same family of rank
`n - c.last`, embedded block diagonally.
-/

namespace Langlands.Endoscopy.SplitBC

open GenericIntertwining
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u

theorem start_add_width_le {n : ℕ} (c : EvenOrthogonal.Cuts n) (k : c.ends) :
    c.start k + c.width k ≤ n := by
  have hs : c.start k ≤ k := Finset.sup_le fun x hx => (Finset.mem_filter.mp hx).2.le
  have hk := (c.bounds k k.2).2
  simp only [EvenOrthogonal.Cuts.width]
  omega

/-- The coordinate `c.start k + i` of the `i`-th basis vector of the block of the cut `k`. -/
def blockPos (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n) (k : c.ends)
    (i : Fin (c.width k)) : Index b n :=
  ⟨c.start k + i, by
    have := start_add_width_le c k
    have := i.2
    cases b <;> simp only [size] <;> omega⟩

/-- The coordinate `c.last + x` of the `x`-th basis vector of the anisotropic kernel of
rank `n - c.last`. -/
def middlePos (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)
    (x : Index b (n - c.last)) : Index b n :=
  ⟨c.last + x, by
    have := last_le c
    have := x.2
    cases b <;> simp only [size] at * <;> omega⟩

/-- The parabolic subgroup of a set of cuts is the stabilizer of its isotropic flag. -/
def FlagStabilizerStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n) (g : points b n F.Carrier),
    g ∈ (standardParabolic (b := b) F c).P ↔
      ∀ k ∈ c.ends, (flag b n F.Carrier k).map
        (Matrix.toLin' g.val.val) = flag b n F.Carrier k

/-- The Levi subgroup is `∏_{k ∈ c.ends} GL_{width k} × G_{n - c.last}`, embedded with the
block of `k` in the coordinates `c.start k + i` and the smaller group in the coordinates
`c.last + x`. -/
def LeviStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n),
    ∃ e : (c.Blocks F.Carrier × points b (n - c.last) F.Carrier) ≃ₜ*
        (standardParabolic (b := b) F c).M,
      ∀ (a : c.Blocks F.Carrier) (h : points b (n - c.last) F.Carrier),
        (∀ (k : c.ends) (i j : Fin (c.width k)),
          (e (a, h)).val.val.val (blockPos b c k i) (blockPos b c k j) =
            (a k).val i j) ∧
        ∀ x y : Index b (n - c.last),
          (e (a, h)).val.val.val (middlePos b c x) (middlePos b c y) = h.val.val x y

/-- The flag and Levi descriptions together. -/
def LeviHypothesesStatement : Prop :=
  FlagStabilizerStatement.{u} ∧ LeviStatement.{u}

end Langlands.Endoscopy.SplitBC
