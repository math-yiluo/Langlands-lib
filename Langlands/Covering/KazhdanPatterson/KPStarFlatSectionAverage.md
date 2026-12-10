# Section averages of flat families

In the section average of Kazhdan and Patterson (§II.1, p. 109), the
height of a torus translate is the product of the heights of the torus
representative and the evaluation point. For a flat section the twist
in the inverse inducing factor cancels the height of the representative.
The remaining height of the evaluation point factors out of the
integral.

The twisted star character is continuous because the Borel height is
continuous and agrees with the torus height on diagonal elements.
Its restriction to the power center is the twist of the original
inducing character, and the product formula gives triviality on
rational diagonal lifts.

`kpNormalizedIntertwining_kpSectionAverage` applies the compatibility
clause of `KPFactorizableSectionsProperties` to a section in
\(\mathcal F_0(\omega)\) at the twisted inducing data. It requires the
global convergence condition \((\lambda+\operatorname{Re}\nu)_i -
(\lambda+\operatorname{Re}\nu)_{i+1} > 1\) for each consecutive pair,
invariant probability measures on the source and Weyl-conjugate
star quotients, and covolume-one additive adelic Haar measure for the
intertwining integral.

Inverse Weyl conjugation permutes the diagonal entries, so the
character on the conjugate subgroup is twisted at the Weyl-translated
parameter. Proposition II.1.2 (p. 110) gives the correspondence for
the raw intertwining operators on pure tensors. The formalized
identity puts this compatibility in flat coordinates by dividing
both sides by the same nonzero height at the Weyl-translated
parameter. The display after the proposition introduces the
Euler-factor modification.
