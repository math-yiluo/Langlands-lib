# Rational twists on both components of the Levi

This comparison connects the normalized induction and Weyl conventions of
AGIKMS, §§1.2–1.3, 1.7 and Appendix A.6, to the two-chart smooth model.
It applies when the parabolic contains the chosen reflection. Write \(i\)
for the inclusion of the special Levi, \(\epsilon\) for the reflection of
order two and \(j_b(y)=\epsilon^b i(y)\) for \(b=0,1\).

Take a continuous homomorphism \(f\) from the enlarged Levi to the points of
an affine group scheme \(M\) over the archimedean field. For a complex
combination \(\lambda\) of rational characters of \(M\),
`Realized.fullParameter` uses `archParameter` for \(f\circ i\).
The two charts give the same pairing

\[
  \langle H_M(f(j_b(y))),\lambda\rangle
    = \nu(\operatorname{splitCoord}(y)),\qquad
  \nu=\operatorname{fullParameter}(\lambda).
\]

Indeed `height_epsilon` evaluates the height of the square on each character.
Twice the value on the reflection is zero in \(\mathbb R\).
`pairing_chart` then follows from multiplicativity and the special Levi
height formula. Conjugating split exponentials by the reflection proves
`parameter_fixed`. In particular the twist is invariant even if reflection
acts nontrivially on the split part. For a Weyl lift with reflection data
carrying the split subspaces, `WeylReflection.pull_fullParameter` identifies
the twist attached to the pulled-back point homomorphism with the pullback
of \(\nu\) for each sign. Its proof evaluates both sides on split
exponentials, using the formula for `pullLevi` on the special Levi.

For a Hilbert representation \(\pi\) of the enlarged Levi,
`Realized.mem_fullSections_iff` characterizes membership in `fullSections`
at this twist by ambient smoothness and the law

\[
 F(g j_b(y)i(n))=
  \big(\delta_P(y)^{1/2}
       \exp\langle H_M(f(j_b(y))),\lambda\rangle\big)^{-1}
      \pi(j_b(y)^{-1})F(g).
\]

Here \(n\) belongs to the special nilradical group and the positive half
modulus is `halfModulus` on the special Levi. `full_covariance` decomposes
\(y\) into its zero Levi part and split exponential, and reverses the order
in the inverse action. The negative chart uses this computation at
\(g\epsilon\) and the reflection relation. Conversely the law with
\(y=m\exp X\) on the positive chart gives the special section law, and
the negative chart at \(y=n=1\) gives the reflection relation.
Smoothness passes between the ambient exponential curves and the two charts
by the realization's Lie algebra equivalence. The representation on the
full Levi need not have a single split exponent on restriction.
