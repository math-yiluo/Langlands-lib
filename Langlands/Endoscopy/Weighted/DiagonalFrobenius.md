# Frobenius at distinguished branches

Write \(B\) for a descended chart of the diagonal pencil and \(A\) for its
deck invariants. For a branch \(o\) in the fibre at zero, `o.basePlace` is
the kernel of evaluation \(A\to K\). It is the contraction of `o.place`
from \(B\), hence maximal by integrality. The arithmetic Frobenius in
`DiagonalInertia` uses the size of this **base** residue field.

* If the combined Galois and deck action has trivial stabilizer at \(o\),
  `Free.baseResidueEquiv` identifies \(A/\mathfrak p_o\) with \(K\).
  Indeed, `DiagonalResidue` proves the evaluation is surjective. Raising to
  \(\#K\) acts trivially on every residue in \(K\), so uniqueness of the
  Frobenius lift gives `Free.deckFrob_eq_one`.
* At either marked branch, the base residue field is \(k\)
  (`markedBaseEquiv`). The formula `frobenius_marked` of `DiagonalFibres`
  sends the value of a function to the value of its deck translate. Hence
  the value of an invariant is fixed by arithmetic Frobenius. This generates
  \(\operatorname{Gal}(K/k)\), so each such value comes from \(k\).
  Constants thus surject onto the quotient. Applying the same formula to
  arbitrary chart functions now proves the Frobenius congruence with
  exponent \(\#k\) for the deck multiplier. By uniqueness we obtain
  `deckFrob_marked`, with the primitive multiplier on the twisted chart
  and the identity on the split chart.
