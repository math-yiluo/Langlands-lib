# Elliptic comparison in an assembled distribution basis

This is a change of basis calculation for Arthur, *A stable trace
formula I. General expansions*, §5 and §7, (7.1)–(7.4), Global Theorem 1,
and the central and noncentral cases in *A stable trace formula II.
Global descent formulas*, §1, pp. 11–16, and §2, Proposition 2.1.
It applies in particular when the new ordinary blocks are constructed
by `JordanAssembly`.

## The two recursions

`CoefficientFamilies.onBlocks` expresses each invariant input
distribution in the new bases of the same spaces \(U_p\). The family
of proper auxiliary transfers keeps the same data, including the
image of each stable auxiliary label and matching of tests. An absent
image remains absent. The endoscopic vectors are unchanged, so the
same lower coefficients give exactly the same proper sum.

In both geometric ranges, synthesis of the new invariant coordinates
recovers the original distribution. The residual therefore has the
same coordinates in the endoscopic basis. Synthesizing the endoscopic
output in the new invariant basis recovers the original endoscopic
distribution, including the distinguished term when present.

The elliptic input support conditions are equivalent in the two bases.
Indeed the ambient condition requires the input to belong to both the
span of the prescribed elliptic orbital forms and the sum of the
admissible semisimple blocks. `BlockSupport` preserves both subspaces.
The auxiliary condition uses unchanged lower inputs. Each inverse
transfer row of a prescribed orbital vector also stays fixed, so the
extended elliptic set on the endoscopic side and its stable subset
are unchanged.

## Restriction to specified semisimple classes

Fix a predicate \(P\) on ordinary semisimple classes. In each part put
\[
  X_p = A_p\bigl(a^{G,\mathcal E}_{\rm ell}\bigr)
         - A_p\bigl(a^G_{\rm ell}\bigr),
\]
where \(A_p\) denotes synthesis in the invariant basis.
Under `EllipticInputs`, `comparison_iff_overClasses` proves that equality
of these coefficients at every admissible extended invariant index
whose class satisfies \(P\) is equivalent to \(X_p\) belonging in every
part to the sum of the remaining blocks. To see why the extended set
suffices, any nonzero difference has at least one nonzero term.
`coefficientRecursion` places the endoscopic support in the extended
set, and the invariant support is orbital elliptic, hence also in that
set. This use of the recursion requires no comparison theorem.

Assembly preserves \(X_p\) and the sum of the remaining blocks. This
proves equivalence even though nonorbital entries in transfer rows
can change. For the stable assertion the residual coordinates agree,
and `BlockSupport` preserves admissibility and centrality of each
extended index. Taking \(P\) to be unrestricted, noncentral in the
quotient, or central in the quotient gives `onBlocks_comparison`,
`onBlocks_noncentral` and `onBlocks_central`, respectively.
