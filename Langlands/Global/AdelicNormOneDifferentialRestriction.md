# Norm-one differentials as restricted ambient differentials

Fix a number field \(F\), an affine group scheme \(G\) over \(F\) that is smooth of
relative dimension \(d\), and an embedded Lie atlas `atlas` of the archimedean norm-one
subgroup \(G(F_\infty)^1\) of dimension \(e\). Write \(G(\mathbb A)^1\) for the adelic
norm-one subgroup and \(S\) for the smooth rational-invariant functions on \(G(\mathbb A)\)
(`FinitePlotSmoothRationalFunctions`).

## Statements

- `exists_normOneDifferential_eq_envelopingRestriction`: for every linear combination
  \(D\) of words in the invariant vector fields of the norm-one atlas
  (`NormOneDifferentialWord e`) there is an element \(a\) of the adelic enveloping algebra
  such that, for every \(f \in S\) and every \(x \in G(\mathbb A)^1\),
  \[
    \bigl|D\bigl(f|_{G(\mathbb A)^1}\bigr)(x)\bigr| = |(a f)(x)| .
  \]
  The same \(a\) serves every \(f\) and every \(x\). The action of \(a\) is
  `adelicEnvelopingAction` with the supplied differential commutator `hcalc`.
- `isNormOneCr_evaluate_of_level`: if \(f \in S\) is right invariant under a compact
  subgroup \(L\) of \(G(\mathbb A_f)\), then its restriction to \(G(\mathbb A)^1\) is left
  invariant under the rational norm-one points, right invariant under \(L\), and has smooth
  archimedean slices in the norm-one atlas. This is the predicate `IsNormOneCr atlas ∞ L`.

## Proof

Each basis vector of the norm-one Lie algebra is pushed forward along the immersion of
\(G(F_\infty)^1\) into \(G(F_\infty)\) to a real tangent vector of \(G(F_\infty)\), and a
word in these basis vectors is sent to the corresponding product in the complexified
universal enveloping algebra. On a word, the norm-one derivative of the restricted slice
equals the restriction of the ambient iterated derivative. This is the chain rule for
invariant derivatives along a smooth group homomorphism
(`groupDirectionalValue_comp_hom`), applied by induction on the word. Linearity extends
the identity to linear combinations of words, and taking norms gives the first statement.

For the second statement, rational invariance comes from `evaluate_rational_mul` and right
invariance from membership in the level submodule. Smoothness of each archimedean slice is
the composition of the smooth slice of \(f\) on \(G(F_\infty)\) with the smooth inclusion of
the norm-one subgroup.

The module repeats the restriction argument of
`Langlands.Global.AdelicNormOneUniformGrowthFamily`, whose helper lemmas are private there,
and exposes its two conclusions for a single function.
