# The Weyl sum for a compact Cartan in a Hermitian grading

Choose a positive system on the full Cartan root system consisting of the
compact positive roots and the roots of the positive part of the grading.
`HermitianCartanRootData` records this partition in split pinned models
of the full and compact complex Lie algebras. The lattice identification
intertwines the compact Weyl action with its action in the full group.
The representatives `c` give a unique decomposition `c j * w` of each
full Weyl element with `w` in the compact Weyl group. Evaluation on the
translated point is pullback of weights by `c j`. The sum takes one term
for each coset `c j W_K`. Distinct compact Weyl orbits of the translated
points are indexed by the double cosets `Stab_W(t) \ W / W_K`. The two
index sets agree when the full Weyl stabilizer is trivial.

The common highest weight of the two representations is a hypothesis.
In an application to positive nilradical invariants, the degree zero
case of the nilradical cohomology formula supplies that highest weight.
An application using the dual of the negative invariants of the
contragredient also needs to identify that dual with the positive
invariants.
The common integral shift pairs to one with each simple coroot in both
models. The statement allows split models on a common covering Cartan
when the shift needs a larger character lattice.

For each coset, divide the compact trace at its translated point
by the product of `1 − α(t)⁻¹` for the weights of the positive part
at that point. The sum of the quotients equals the full trace at `t`.
The regularity condition is that none of the full positive roots
evaluates to one.

This identity comes from Weyl's character formula for the full and
compact highest weight representations. See Milne, *Algebraic Groups*
(2017), Theorem 22.52, printed p. 480, with its errata for characteristic
zero. The Levi highest weight in degree zero is the case of Knapp and
Vogan, *Cohomological Induction and Unitary Representations* (1995),
Theorem 4.139, printed pp. 307–308. Labesse, *Pseudo-coefficients
très cuspidaux et K-théorie* (1991), §1, printed pp. 608–609, gives
the noncompact root product in the spinor character ratio. Section 2,
printed pp. 609–610, uses the spinor characters in the index distribution
and its trace formula.
