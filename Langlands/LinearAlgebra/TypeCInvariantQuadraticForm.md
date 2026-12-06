# Weyl-invariant quadratic forms in type C

The module `Langlands.LinearAlgebra.TypeCInvariantQuadraticForm` classifies the
integral quadratic forms on the cocharacter lattice of a root datum of type
\(C_{r+1}\) that are invariant under all coreflections. The work is done on the
root datum alone, with no coordinates and no group scheme.

## Setting and main theorem

Let `P : RootDatum I X Y` be a reduced root datum with `I` finite, whose coroots
span `Y` (`P.corootSpan ℤ = ⊤`). Let `b : P.Base` be a base and
`e : b.support ≃ Fin (r + 1)` a numbering of its simple roots such that
`P.pairing i j = CartanMatrix.C (r + 1) (e i) (e j)` for simple roots `i`, `j`.
Here `P.pairing i j` is \(\langle \alpha_i, \alpha_j^\vee\rangle\).

Mathlib's `CartanMatrix.C (r + 1)` has \(2\) on the diagonal, \(-1\) at
\((t, t+1)\) for \(t < r\), and \(-1\) at \((t+1, t)\) for \(t + 1 < r\).
For \(r \ge 1\), the entry at \((r, r-1)\) is \(-2\). All other off-diagonal
entries are zero. When \(r = 0\), \(C_1\) is the one-by-one matrix \((2)\).
The long simple root has index `Fin.last r` and every entry of its row
\(\langle\alpha_{\mathrm{last}}, \alpha_j^\vee\rangle\) is even. For \(r \ge 1\),
its coroot \(\alpha_{\mathrm{last}}^\vee\) is the short simple coroot.

The theorem `classification P b e hC hP` states:

1. for every integer \(m\) there is exactly one `Q : QuadraticForm ℤ Y` with
   `Q (P.coreflection i y) = Q y` for all roots `i` and all `y`, and
   \(Q(\alpha_{\mathrm{last}}^\vee) = m\);
2. every such invariant form \(Q\) satisfies, for every root \(i\):
   if \(\langle\alpha_i,\alpha_j^\vee\rangle\) is even for all \(j\), then
   \(Q(\alpha_i^\vee) = Q(\alpha_{\mathrm{last}}^\vee)\); and if
   \(\langle\alpha_i,\alpha_j^\vee\rangle\) is odd for some \(j\), then
   \(Q(\alpha_i^\vee) = 2\,Q(\alpha_{\mathrm{last}}^\vee)\).

In type \(C\) the roots whose pairings are all even are the long roots. The
invariant form normalized to \(1\) at the coroot of the long simple root takes
value \(1\) at the coroots of long roots and \(2\) at the coroots of short roots.
The Lean statement formulates these two cases using pairing parity, which is
defined for any root datum.

## The values at simple coroots

The Cartan matrix part is elementary. `weight t` is \(1\) at `Fin.last r` and
\(2\) elsewhere. `weight_mul_C_comm` checks that
\(\mathrm{weight}(t)\,C_{ts} = \mathrm{weight}(s)\,C_{st}\), and
`eq_weight_mul_of_mul_C_comm` shows, by descending induction along the chain
\(r, r-1, \dots, 0\) and the entries \(C_{t,t+1} = -1\) (`C_succ`), that any
function \(v\) on the nodes with \(v(t)\,C_{ts} = v(s)\,C_{st}\) equals
\(\mathrm{weight}(t)\,v(\mathrm{last})\).

For a quadratic form \(Q\) with polar form \(B(x,y) = Q(x+y) - Q(x) - Q(y)\),
invariance under the coreflection at \(i\) gives
\(B(\alpha_i^\vee, y) = Q(\alpha_i^\vee)\,\langle\alpha_i, y\rangle\)
(`Langlands.Covering.Dual.polarBilin_coroot`). Evaluating at \(y=\alpha_j^\vee\)
and using the symmetry of \(B\) gives `coroot_value_mul_pairing`:

\[
Q(\alpha_i^\vee)\,\langle\alpha_i,\alpha_j^\vee\rangle
 = Q(\alpha_j^\vee)\,\langle\alpha_j,\alpha_i^\vee\rangle .
\]

On simple roots this is the hypothesis of `eq_weight_mul_of_mul_C_comm`, so
`coroot_value_simple` gives
\(Q(\alpha_i^\vee) = \mathrm{weight}(e\,i)\,Q(\alpha_{\mathrm{last}}^\vee)\).

## Uniqueness

Because the coroots span `Y`, the simple coroots form a \(\mathbb Z\)-basis
`Langlands.RootDatumSimpleCorootEquiv.simpleCorootBasis b hP` of `Y`.
`eq_zero_of_simple_coroot` shows that an invariant form \(D\) vanishing at every
simple coroot is zero: by `polarBilin_coroot`, \(B_D(\alpha_i^\vee, \cdot\,) =
D(\alpha_i^\vee)\,\alpha_i = 0\) for each basis vector, so \(B_D = 0\), and
\(2D(y) = B_D(y,y) = 0\) gives \(D = 0\) since \(\mathbb Z\) has no
\(2\)-torsion. If \(Q\) and \(Q'\) are invariant with the same value at
\(\alpha_{\mathrm{last}}^\vee\), then by `coroot_value_simple` they agree at all
simple coroots, and \(Q - Q'\) is invariant, hence zero.

## Existence

`triangularMatrix b e` is the upper triangular matrix on the simple roots with
\(\mathrm{weight}(e\,i)\) on the diagonal and
\(\mathrm{weight}(e\,i)\,C_{e\,i,\,e\,j}\) at \((i,j)\) when \(e\,i < e\,j\).
`triangularBilin` is the bilinear form on `Y` with this matrix in the basis
`simpleCorootBasis` (built with `Basis.constr`), and `standardForm` is its
quadratic form \(y \mapsto \mathrm{triangularBilin}(y,y)\). Then

* `standardForm_coroot`: its value at \(\alpha_i^\vee\) is
  \(\mathrm{weight}(e\,i)\);
* `polar_standardForm_coroot`: its polar form at
  \((\alpha_i^\vee, \alpha_j^\vee)\) is the symmetrization of the matrix, which
  by `weight_mul_C_comm` is \(\mathrm{weight}(e\,i)\,C_{e\,i,\,e\,j}\).

With the hypothesis on the Cartan matrix this says
\(B(\alpha_i^\vee, \alpha_j^\vee) = Q(\alpha_i^\vee)\,\langle\alpha_i,
\alpha_j^\vee\rangle\) for simple \(i\), \(j\); since both sides are linear in
the second argument, `polarBilin_standardForm_coroot` extends this to
\(B(\alpha_i^\vee, y) = Q(\alpha_i^\vee)\,\langle\alpha_i, y\rangle\) for all
\(y\). Conversely, `coreflection_invariant_of_polarBilin` shows that this
identity at a root \(i\) implies invariance under the coreflection
\(y \mapsto y - \langle\alpha_i, y\rangle\,\alpha_i^\vee\), by expanding
\(Q(y - c\,\alpha_i^\vee) = Q(y) - c\,B(y,\alpha_i^\vee) + c^2\,Q(\alpha_i^\vee)\).

So `standardForm` is invariant under the simple coreflections.
`coreflection_invariant_of_simple` passes to all coreflections: the coreflection
at the reflected root \(s_j(\alpha_i)\) is the conjugate
\(s_j^\vee s_i^\vee s_j^\vee\) (`coreflection_reflectionPerm`), and every root is
reached from a simple root by simple reflections
(Mathlib's `RootPairing.Base.induction_reflect`, which needs the reduced and
finite hypotheses). Finally \(m \cdot \mathrm{standardForm}\) is invariant and
takes the value \(m\) at \(\alpha_{\mathrm{last}}^\vee\).

## Values at all coroots

`RootClass P Q m i` says: either \(Q(\alpha_i^\vee) = m\) and all pairings
\(\langle\alpha_i,\alpha_j^\vee\rangle\) are even, or
\(Q(\alpha_i^\vee) = 2m\) and some pairing is odd.

* `rootClass_reflectionPerm`: the class is preserved by the reflection at a
  root \(j\) whose coreflection fixes \(Q\), since \(Q\) takes the same value at
  \(\alpha_i^\vee\) and at its image, and the pairings of the reflected root are
  those of \(\alpha_i\) with the reflected coroots.
* `rootClass_simple` uses \(m = Q(\alpha_{\mathrm{last}}^\vee)\) and the pairing
  lemmas in `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.SymplecticModel`.
  Applying `cartanC_long_even` to the last node proves evenness of the pairings
  with the simple coroots, and `even_pairing_of_simple` extends this to all
  coroots. At each other simple root, `coroot_value_simple` gives value \(2m\),
  and `cartanC_short_odd` supplies a simple coroot with an odd pairing.
* `rootClass`: by `RootPairing.Base.induction_reflect` every root is in its
  class.

The two classes exclude each other, which gives part 2 of `classification`.

## Source

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), pp. 187–275, literature ID
`gan-gao-2018-langlands-weissman-program`; retained PDF SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`, in which the
PDF page is the printed page plus 18.

* §16.1.2, printed p. 265 (PDF p. 283): for \(\mathrm{Sp}_{2r}\) the double
  cover is given by the unique Weyl-invariant quadratic form \(Q\) on \(Y\) with
  \(Q(\alpha_1^\vee) = 1\), where \(\alpha_1^\vee\) is the short simple coroot
  (Gan and Gao number the long simple root first), and then
  \(Q(\alpha_i^\vee) = 2\) for \(2 \le i \le r\).
* §16.3, printed p. 268 (PDF p. 286): for \(\mathrm{GSp}_{2r}\), with the long
  simple root \(\alpha_r = 2e_r^* - e_0^*\) numbered last as in
  `CartanMatrix.C`, the form restricting to the one of \(\mathrm{Sp}_{2r}\) has
  \(Q(\alpha_r^\vee) = 1\) and \(Q(\alpha_i^\vee) = 2\) for \(1 \le i \le r-1\).

The source asserts uniqueness and the values without proof. The argument above
(the relation \(Q(\alpha_i^\vee)\langle\alpha_i,\alpha_j^\vee\rangle =
Q(\alpha_j^\vee)\langle\alpha_j,\alpha_i^\vee\rangle\), the simple-coroot basis,
and the triangular construction) is the standard one for invariant forms on a
root datum whose coroots span the lattice, written out here for type \(C\).
