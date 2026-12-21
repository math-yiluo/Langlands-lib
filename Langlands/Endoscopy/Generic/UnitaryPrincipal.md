# Negative simple representatives for unitary nilpotents

Let $F$ have characteristic zero and $E=F[\sqrt a]$ with $a$ nonsquare.
Take the quasi-split unitary group of size $n+1$ for the signed
antidiagonal $J$ of AGIKMS Appendix A.3. Let $X$ be a rational Lie
algebra element, nilpotent with $X^n\ne0$.

`UnitaryPrincipalStatement` gives a rational unitary element $g$ and a
family of nonzero $t_i\in E$ such that
$$
 g^{-1} X g = \sum_{i=0}^{n-1} t_i e_{i+1,i}.
$$
The sum is `UnitaryRegular.upper t` transposed. In size one it is empty.

This is a representative calculation for the regular terms in the
Whittaker coefficient argument of AGIKMS D.1.2 and D.3. It gives existence
without selecting a unique tuple for each rational orbit.
