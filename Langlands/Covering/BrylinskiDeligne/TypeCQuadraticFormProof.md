# Proof of the classification of Weyl-invariant quadratic forms in type C

The theorem `Langlands.Covering.BrylinskiDeligne.typeCQuadraticForm` proves
`Langlands.Covering.BrylinskiDeligne.TypeCQuadraticFormStatement.{u}` of the
module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverSymplectic`.

## The statement

Let `P : RootDatum I X Y` (with `I`, `X`, `Y` in one universe `u`) be a reduced
root datum with `I` finite whose coroots span `Y`, let `b` be a base, and let
`e : b.support ≃ Fin (r + 1)` number the simple roots so that
`P.pairing i j = CartanMatrix.C (r + 1) (e i) (e j)` on simple roots. In
Mathlib's convention for `CartanMatrix.C` the simple root numbered `Fin.last r`
is the long one. Then:

1. for every integer \(m\) there is exactly one integral quadratic form on `Y`
   invariant under all coreflections whose value at the coroot
   \(\alpha_{\mathrm{last}}^\vee\) of that simple root is \(m\);
2. every such invariant form \(Q\) takes the value
   \(Q(\alpha_{\mathrm{last}}^\vee)\) at the coroot of each root \(i\) with
   \(\langle\alpha_i,\alpha_j^\vee\rangle\) even for all \(j\), and the value
   \(2\,Q(\alpha_{\mathrm{last}}^\vee)\) at the coroot of each root \(i\) with
   \(\langle\alpha_i,\alpha_j^\vee\rangle\) odd for some \(j\).

## The proof

After introducing the data, the theorem applies
`Langlands.LinearAlgebra.TypeCInvariantQuadraticForm.classification P b e hC hP`,
whose conclusion is exactly the body of the statement. That theorem is proved
in the module `Langlands.LinearAlgebra.TypeCInvariantQuadraticForm` directly on
the root datum, without coordinates:

* For an invariant form \(Q\) with polar form \(B\), invariance under the
  coreflection at \(i\) gives \(B(\alpha_i^\vee, y) =
  Q(\alpha_i^\vee)\langle\alpha_i, y\rangle\)
  (`Langlands.Covering.Dual.polarBilin_coroot`), and symmetry of \(B\) gives
  \(Q(\alpha_i^\vee)\langle\alpha_i,\alpha_j^\vee\rangle =
  Q(\alpha_j^\vee)\langle\alpha_j,\alpha_i^\vee\rangle\). Along the chain of the
  Dynkin diagram of \(C_{r+1}\) this forces \(Q(\alpha_i^\vee) =
  2\,Q(\alpha_{\mathrm{last}}^\vee)\) at every other simple coroot.
* Uniqueness: the simple coroots form a \(\mathbb Z\)-basis of `Y`
  (`Langlands.RootDatumSimpleCorootEquiv.simpleCorootBasis`), so an invariant
  form vanishing at them has zero polar form and is zero.
* Existence: the quadratic form of the bilinear form whose matrix on the simple
  coroots is upper triangular, with \(1\) at the long node and \(2\) at the
  other nodes on the diagonal and the symmetrized Cartan entries above it, has
  polar form \(B(\alpha_i^\vee, y) = Q(\alpha_i^\vee)\langle\alpha_i,y\rangle\)
  at every simple coroot. It is therefore invariant under the simple
  coreflections and, by Mathlib's `RootPairing.Base.induction_reflect`, under
  all coreflections; its multiples by \(m\) give every value.
* For the values on all coroots, the proof uses the pairing lemmas in
  `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.SymplecticModel`.
  At the long simple root, `cartanC_long_even` gives even pairings with the
  simple coroots and `even_pairing_of_simple` gives even pairings with every
  coroot. At each other simple root, `cartanC_short_odd` supplies an odd pairing.
  The proof transports these parity conditions together with the respective
  values \(m = Q(\alpha_{\mathrm{last}}^\vee)\) and \(2m\) to every root by
  `RootPairing.Base.induction_reflect`.

The Markdown page of `Langlands.LinearAlgebra.TypeCInvariantQuadraticForm`
describes each step and its lemmas.

## Source

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), pp. 187–275, literature ID
`gan-gao-2018-langlands-weissman-program`, retained PDF SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`:

* §16.1.2, printed p. 265 (PDF p. 283): \(\mathrm{Sp}_{2r}\) and its unique
  Weyl-invariant form with value \(1\) at the short simple coroot (the coroot of
  the long simple root, which Gan and Gao number first) and \(2\) at the other
  simple coroots;
* §16.3, printed p. 268 (PDF p. 286): the same values for the restriction to
  \(\mathrm{Sp}_{2r}\) of a cover of \(\mathrm{GSp}_{2r}\), with the long simple
  root numbered last.

Gan and Gao state the uniqueness and the values without proof; the Lean proof
is the argument summarized above.
