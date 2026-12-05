import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Torus.TensorSymbol
import Langlands.GroupScheme.Dynamic.GeneralLinearRationalPoints

/-! # Split pinnings of `GL_r` in diagonal coordinates: statement

* `GeneralLinear.IsDiagonalCoordinates p e`: the additive isomorphism
  `e : Y → ℤ^r` from the cocharacter lattice of the pinned torus of a split pinning `p` of
  `GL_r` gives the diagonal matrices of the cocharacter points, `y(a) = diag(a^{e(y)_i})`,
  sends every coroot of `p` to `e_i − e_j` for some `i ≠ j`, the matching root is
  `y ↦ e(y)_i − e(y)_j`, and every `e_i − e_j` with `i ≠ j` is the image of a coroot.
* `GeneralLinearDiagonalPinningStatement` (stated, not proved here): over every field and for
  every `r`, `GL_r` has a split pinning with such coordinates whose simple coroots are the
  adjacent differences `e_i − e_{i+1}`.

Source: J. S. Milne, *Algebraic Groups* (2017), Examples 17.88, 21.6, 21.16 and 21.40.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.GeneralLinear

variable {k : Type u} [Field k] {r : ℕ}

/-- **Diagonal coordinates on a split pinning of `GL_r`.** The additive isomorphism
`e : Y → ℤ^r` from the cocharacter lattice of the pinned torus sends a cocharacter `y` to the
exponents of its diagonal matrices: for every unit `a`, the point `y(a)` of `GL_r(k)` is
`diag(a^{e(y)_1}, …, a^{e(y)_r})`. Moreover every coroot of `p` is sent to `e_i − e_j` for some
`i ≠ j`, the root with that coroot pairs with every cocharacter `y` as `e(y)_i − e(y)_j`, and
every difference `e_i − e_j` with `i ≠ j` is the image of a coroot. -/
def IsDiagonalCoordinates (p : SplitPinning (groupScheme (Fin r) (CommRingCat.of k)))
    (e : cocharacterLattice p.torus ≃+ (Fin r → ℤ)) : Prop :=
  (∀ (y : cocharacterLattice p.torus) (a : kˣ),
    ((rationalPointsEquiv r (CommRingCat.of k)
        (rationalPoints.map p.inclusion (TorusSymbol.cocharacterPoint y a)) :
          Matrix (Fin r) (Fin r) k)) =
      Matrix.diagonal fun i => ((a ^ e y i : kˣ) : k)) ∧
  (∀ j : p.rootIndex, ∃ a b : Fin r, a ≠ b ∧
    e (p.rootDatum.coroot j) = Pi.single a 1 - Pi.single b 1 ∧
    ∀ y : cocharacterLattice p.torus, p.rootDatum.root' j y = e y a - e y b) ∧
  ∀ a b : Fin r, a ≠ b → ∃ j : p.rootIndex,
    e (p.rootDatum.coroot j) = Pi.single a 1 - Pi.single b 1

/-- **`GL_r` has a split pinning in diagonal coordinates.** Over every field `k` and for every
`r`, the general linear group scheme `GL_r` over `k` has a split pinning `p` with diagonal
coordinates `e` whose simple coroots are the adjacent differences `e_a − e_{a+1}`. -/
def _root_.Langlands.GroupScheme.GeneralLinearDiagonalPinningStatement : Prop :=
  ∀ (k : Type u) [Field k] (r : ℕ),
    ∃ (p : SplitPinning (groupScheme (Fin r) (CommRingCat.of k)))
      (e : cocharacterLattice p.torus ≃+ (Fin r → ℤ)),
      IsDiagonalCoordinates p e ∧
        ∀ j ∈ p.base.support, ∃ (a : Fin r) (h : (a : ℕ) + 1 < r),
          e (p.rootDatum.coroot j) = Pi.single a 1 - Pi.single ⟨(a : ℕ) + 1, h⟩ 1

end Langlands.GroupScheme.GeneralLinear
