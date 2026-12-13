# Weyl quotients for the finite central product

Fix a compact Cartan `t` of a connected linear real reductive group.
An element of the derived group fixes `t` pointwise exactly when it fixes
the derived Cartan. This follows from equivariance of the Lie inclusion
and triviality of the adjoint action on the central remainder. Multiplying
by an element of the connected centre leaves the condition unchanged.
This gives the Cartan subgroup inclusion.

To compare normalizers, write any group element as `x z` with `x` derived
and `z` central. Conjugation by a derived element acts on `x` and fixes `z`.
The Cartan subgroup membership test therefore gives the normalizer
membership test in both directions. The same factorization shows that an
included normalizer element centralizes the whole Cartan subgroup exactly
when it centralizes the derived Cartan subgroup. This compares the kernels
of `weylConjugation` and proves injectivity on the Weyl quotients. Every
normalizer element has a derived representative in its class, since its
central factor normalizes and centralizes the Cartan subgroup. This gives
surjectivity and `derivedWeylEquiv` with its formula on representatives.

The compact Cartan normalizer preserves the Cartan Lie algebra by the
exponential test. Equivariance for inverse adjoints proves restriction of
the action on forms. In the direct sum coordinates `derivedCompactEquiv`,
the restricted adjoint is the product of its derived restriction and the
identity on the centre, so its determinant equals the derived determinant.

These internal comparisons concern the structural reduction in
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), II.5.1 and
proof of II.5.4, printed pp. 40–41.
