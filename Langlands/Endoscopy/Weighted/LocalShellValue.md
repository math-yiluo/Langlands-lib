# The local family value from a single radical shell

This is a reduction of the transverse local calculation for the weighted Lie fundamental lemma. Fix a proper base Levi, an integral model, a regular parameter and one chamber $a$. The function `LocalLieFamily.fullWeight` on the ambient rational points is the volume of the projected hull of the negatives of all the chamber heights. It agrees with the weight on the stabilizer quotient of each rational class.

`LocalLieFamily.RadicalShell` imposes two conditions for each class. The ratio of the Levi discriminant factor to the ambient factor is $r$. For every Levi element $m$ and every element $n$ of the radical of $a$ outside the integral subgroup, if conjugation by $(mn)^{-1}$ sends the class representative to the integral Lie lattice, then the full weight at $n$ is $d$. The same $r,d$ work for every class.

For $r\ge 1$ and $d\ge 0$, `value_of_radicalShell` proves

$$
  J(b,\chi)= d(1-r^{-1})\,\mathrm{mass}(b,\chi).
$$

Here the mass uses the same class coefficients, discriminant factors and quotient measures as the weighted value, with the volume factor omitted.

The proof first checks invariance under right multiplication by integral elements. Left multiplication by a Levi element translates the projected hull and preserves its volume. On the integral subgroup all vertices are zero, and the relative space is nonzero by properness, so this volume vanishes. On the chosen Iwasawa cell these invariances and the integral lattice test turn the hypotheses into `ToralCell.ShellWeight`. Right invariance under an open subgroup gives measurability on each stabilizer quotient. The shell integral formula applies to the comparison measures from face descent. Transport along the equality of class representatives restores the original quotient, and pulling out the two constant complex factors restores the class coefficient and discriminant. Finally the proof sums the resulting identities over the classes.
