# Root spaces under the derived inclusion

`derivedComplexInclusion` and `derivedComplexProjection` extend the real
inclusion and projection by complex linearity. On pure tensors the
projection is a left inverse, the inclusion intertwines the derived
adjoint action, and it respects the Cartan involution because the dagger
is inherited. Tensor induction extends all three identities. In particular
membership in the complexified compact Lie algebra is preserved and
reflected, by its fixed point description.

For a compact Cartan `t`, pull back a form on the derived Cartan along
`derivedCompactProjection`. A bracket with a real Lie vector is unchanged
when that vector is replaced by the inclusion of its projection, since
the difference is central. Applying this on pure tensors and extending
by addition gives the two bracket identities used in the proof.

* A derived vector satisfies the root equations exactly when its image
  satisfies the pulled back equations. In the reverse direction test
  on the included Cartan and use injectivity.
* Projection followed by inclusion fixes every bracket of a real vector
  with a complex vector. For a nonzero form, test the root equation at
  a Cartan element where the pullback is nonzero and cancel this scalar.
  Every vector of the pulled back root space is then fixed by this same
  composite, proving equality with the image of the derived root space.

Injectivity gives the equivalence of root conditions, and the compact
Lie algebra comparison gives the equivalence for compact roots. Every
root upstairs factors through projection because roots vanish on the
central remainder.

These internal comparisons supply the root data for the central product
used in Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), II.5.1 and
proof of II.5.4, printed pp. 40–41.
