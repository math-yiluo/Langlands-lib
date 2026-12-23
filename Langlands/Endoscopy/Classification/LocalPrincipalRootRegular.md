# Regular scalars on cocharacter lines

`RootRegularStatement` describes exceptional parameters for the central
families of `LocalPrincipalFamily`. This elementary polynomial argument
is internal to the passage between regular loci in the principal Jacquet
comparison of Xu, Appendix A.

Fix $t\in F^\times$ and write $b=a/t$. The assertion has three parts.

* For an extension $K/F$, a polynomial $P$ over $K$, $z\in K^\times$ and
  an integer $m$, if $P(z)\ne0$ then only finitely many $a\in F^\times$
  satisfy $P(z b^m)=0$.
* Take a finite family of inequalities $b^{m_i}\ne c_i$ with $c_i\in K$.
  Each must hold at some scalar, which may depend on $i$. There is a
  nonzero polynomial over $F$ whose nonvanishing on $F^\times$ is
  equivalent to all the inequalities together. This applies, for example,
  to preserving distinctness of eigenvalues multiplied by different
  powers of $b$. Over a finite base field a nonzero polynomial can vanish
  at every unit.
* For a finite family of `RootLine` data there is one polynomial over $F$
  nonzero at $t$ such that its nonvanishing at $a$ implies
  `RootLine.RegularScalar` at $b$ for every member. This means that all
  the χ-data arguments of `SimultaneousTransfer.rootArgument` remain
  nonzero after the prescribed norm changes. The splitting fields of the
  different products need not coincide.

The result does not address strong regularity of a group element beyond
the stated polynomial tests. The parameter $1$ itself can be exceptional.
