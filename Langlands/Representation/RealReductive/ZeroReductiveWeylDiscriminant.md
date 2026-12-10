# The Weyl discriminant of `⁰G`

The module `Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant`
compares the regular set of a real reductive group `G` of inner type with the
regular set of the real reductive structure `R.zeroReductive hR` on its subgroup
`⁰G = R.zeroGroup`. The main result is `isRegular_zeroReductive_iff`: for
`g ∈ ⁰G`, `(R.zeroReductive hR).IsRegular g ↔ R.IsRegular (g : G)`. It is
`weylDiscriminant_zeroReductive`, which states that the two Weyl discriminants
agree on `⁰G`, unfolded.

Write \(\mathfrak g\) for `R.lieAlgebra`, \({}^0\mathfrak g\) for
`R.lieZeroGroup` (the elements whose one-parameter subgroups lie in `⁰G`), and
\(\mathfrak s\) for `R.lieSplitComponent`, the Lie algebra of the split
component \(A_G = \exp\mathfrak s\). Let \(d = \dim\mathfrak s\).

## The decomposition of the Lie algebra

For a group of inner type, `disjoint_lieSplitComponent_lieZeroGroup` and
`isCompl_lieZeroGroup_lieSplitComponent` give
\(\mathfrak g = {}^0\mathfrak g \oplus \mathfrak s\). Both rest on
`splitComponentProduct`. Its clauses show that an element \(X\) of
\(\mathfrak s\) with \(\exp X \in {}^0G\) is zero, which gives the trivial
intersection. Every element of \(\mathfrak g\) is a sum of elements of the two
summands by `exists_sub_mem_lieZeroGroup` of the module
`Langlands.Representation.RealReductive.CartanSubgroupNormalizer`, which uses
the direct product \(G = {}^0G \times A_G\).

`mem_lieAlgebra_zeroReductive` identifies the Lie algebra of
`R.zeroReductive hR` with \({}^0\mathfrak g\) inside the ambient algebra `𝔸`.
`zeroReductiveLieEquiv hR` is the resulting real linear equivalence
`(R.zeroReductive hR).lieAlgebra ≃ₗ[ℝ] R.lieZeroGroup`.

## The adjoint action

`adjoint_mem_lieZeroGroup` shows that \(\operatorname{Ad}(g)\) preserves
\({}^0\mathfrak g\), since \(\exp(t\operatorname{Ad}(g)X) = g\exp(tX)g^{-1}\)
and \({}^0G\) is normal. `adjointZero g` is the restriction of
\(\operatorname{Ad}(g)\) to \({}^0\mathfrak g\).

`adjoint_eq_self_of_mem_lieSplitComponent` shows that for a group of inner
type \(\operatorname{Ad}(g)\) is the identity on \(\mathfrak s\). Since \(A_G\)
is central, each \(g\) commutes with every \(\exp(tX)\), \(X \in \mathfrak s\),
and differentiating at \(t = 0\) shows that \(g\) commutes with \(X\) in `𝔸`.
`adjoint_exp_of_mem_lieSplitComponent` shows that \(\operatorname{Ad}(\exp Y)\)
is the identity on \(\mathfrak g\) for \(Y \in \mathfrak s\), because \(Y\)
is central in \(\mathfrak g\). This needs no inner-type hypothesis.

## Characteristic polynomials

In a basis adapted to \(\mathfrak g = {}^0\mathfrak g \oplus \mathfrak s\),
\(\operatorname{Ad}(g)\) is block diagonal with blocks `adjointZero g` and the
identity. Hence `charpoly_adjoint_eq` states
\[
  \det(T - \operatorname{Ad}(g)) =
  \det\bigl(T - \operatorname{Ad}(g)|_{{}^0\mathfrak g}\bigr)\,(T-1)^d .
\]
`charpoly_adjoint_zeroReductive` identifies, for \(g \in {}^0G\), the
characteristic polynomial of the adjoint action of `R.zeroReductive hR` with
that of `adjointZero g`, by conjugating with `zeroReductiveLieEquiv hR`.

The Weyl discriminant coefficients \(D_j(g)\) of the module
`Langlands.Representation.RealReductive.Regular` are the coefficients of
\(\det((t+1) - \operatorname{Ad}(g))\). Substituting \(T = t + 1\) turns the
factor \((T-1)^d\) into \(t^d\), so `weylDiscriminantCoefficients_eq` states,
for \(g \in {}^0G\),
\[
  D_j^{G}(g) =
  \begin{cases} D_{j-d}^{{}^0G}(g) & d \le j,\\ 0 & j < d. \end{cases}
\]

## Equality of the discriminants

The Weyl discriminant is \(D_\ell\), where \(\ell\) is the least index for
which \(D_\ell\) is nonzero somewhere on the identity component. The proof of
`weylDiscriminant_zeroReductive` shows that the index for \(G\) is the index
for \({}^0G\) plus \(d\). The product decomposition gives a continuous
homomorphism \(p : G \to {}^0G\) that fixes \({}^0G\) and writes each \(g\) as
\(p(g)\exp Y\) with \(Y \in \mathfrak s\). Since \(\operatorname{Ad}(\exp Y)\)
is trivial, \(D_j^G(g) = D_j^G(p(g))\). The map \(p\) sends the identity
component of \(G\) into that of \({}^0G\), and the inclusion sends the identity
component of \({}^0G\) into that of \(G\). By the shift formula above, for each
\(j\), \(D^G_{j+d}\) is nonzero somewhere on the identity component of \(G\)
exactly when \(D^{{}^0G}_j\) is nonzero somewhere on the identity component of
\({}^0G\), and \(D^G_j\) vanishes on \(G\) for \(j < d\). So the least indices
differ by \(d\), and the shift formula at the least index gives
\(D^{{}^0G}_{\ell - d}(g) = D^G_\ell(g)\) on \({}^0G\).

## Sources

- N. R. Wallach, *Real Reductive Groups I* (1988), §2.2.2, printed p. 48,
  defines `⁰G` and gives its direct product with the split component on the
  subgroup acting trivially on the centre of the Lie algebra, the product that
  `splitComponentProduct` states for groups of inner type. Section 2.4.4, printed p. 63, defines the Weyl
  discriminant through the coefficients of \(\det((t+1) - \operatorname{Ad}(g))\).
  The comparison of the discriminants of \(G\) and \({}^0G\) in this module is
  derived from these definitions; Wallach does not state it in this form.
  `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
