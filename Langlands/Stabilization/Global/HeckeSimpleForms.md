# The simple groups in the twisted comparison

Arthur, *The Endoscopic Classification of Representations*, §3.2, pp. 134–137, (3.2.3)–(3.2.6), §3.3, p. 144, (3.3.15), and §3.4, pp. 149–150, compares the invariant and stable contributions of a simple group by subtracting the proper transfers. Compare Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 93–96, especially (4.3.16)–(4.3.21). `HeckeSimpleFormsStatement` constructs the ordinary part of this comparison for the simple indices of a twisted system.

## The family and its weights

Fix a twisted system \(P\) on an ordinary diagram \(D\), the ordinary inputs, and expansions for \(P\) with stable forms `P.forms`. A choice `SimpleSites` specifies which indices are simple, the symmetries of the test functions, and `OrdinaryInputs` for the simple groups. It also supplies a **global** cohomology condition on the cocycles of the representatives. Local cohomology in a global datum alone does not serve as that hypothesis. `datum` retains the subgroup, twisted element and actual cocycle, using the hypothesis to express cohomology relative to the common cocycle. Ellipticity comes from the global coefficient data.

`weight_pos` proves positivity of the rational coefficient for every index. The three ambient models give a positive component order. `deltaFacts` gives a positive barred centre order, and `automorphismIndices` gives finiteness of the outer group, whose cardinality is positive. Thus their reciprocal product in (3.2.6) is positive. `family` takes these real weights at the simple indices with the specified complex coefficients of `P.system`.

For a simple index \(j\), the stage uses the ordinary discrete model from `HeckeFull` and the transfer of \(j\) itself. The invariant classes at \(t\ge 0\) are obtained by descent from the level expansion of the invariant form of the designated component at `P.site j`. At negative radii `invariantClasses` is defined to be zero. The stable classes are exactly the \(j\)-coordinate of the given twisted expansion. That coordinate expands the ordinary residual on the same component.

## Proper products

`Products` assumes symmetric matching and factorization of the transferred stable terms of the proper data. More precisely, `Factors` describes each grouped component on symmetric tests by a convergent sum. For each summand a linear map takes the test to the algebraic tensor product of symmetric test spaces of two lower groups. `pairing` evaluates the tensor product of their stable components, multiplying the two scalar values on a pure tensor. The two degrees add to the ambient degree. `Factors` also requires the direct sum rules on archimedean coordinates and unramified polynomials for all transported lower parameters realizing the two labels. The test maps and these rules are factorization inputs.

If the sum is nonzero, one pairing is nonzero. If either stable functional vanished on symmetric tests, its tensor product would vanish identically. `Factors.source` thus obtains two lower stable occurrences before invoking any induction hypothesis.

## Class identities and specialization

The ordinary links use quasisplitness at the designated auxiliary component. For a match, `D.Inputs.realizes` identifies the source and target extensions with the restrictions of a common transfer pair. The target is `Coordinates.Target.Fits.adelic`. `Inputs.target_other` proves that the extended target test vanishes away from that index. The component used for a particular nonzero extended target test is therefore determined by this restriction.

`lower_expands` obtains the stable expansions on the proper groups from their stable reductions. `properSystem` uses these expansions, the proper transfer system of \(D\), and the actual difference between the component invariant and the residual. The subtraction theorem for the diagram supplies its total identity.

`proper_comparison` gives the level identity and the class identity for every grouping into a small type. Level expansions subtract. The global expansion of their difference is the difference of the class expansions by `Expands.sub` and uniqueness of descent. Specializing the class identity by the embedding of \(j\) and evaluating at \((t(\psi),c(\psi))\) gives `HeckeSimple.Difference`. On every admissible level the invariant contribution minus the stable contribution is the sum over active proper data, with the ordinary weights and the composite class maps. No support classification is needed for this formula.

Finally assume `R.Below n` and `Φ.Separates`. The induction uses support and exhaustion only for degrees strictly below \(n\). For a pair \((t,c)\) outside the simultaneous image the direct sum rules rule out a product source. Every proper component therefore vanishes on symmetric matches. Evaluating the class identity at \(c\) gives equality of the two simple-group components on symmetric tests. Their common value need not vanish by this argument alone.
