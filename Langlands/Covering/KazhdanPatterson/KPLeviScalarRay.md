# Separating Levi blocks by scalar perturbations

For a Levi element $x=(x_i)$ over a field $F$, `KPLeviClass.scalarRay` sends
$t\in F^\times$ to the tuple $(t^i x_i)_i$, numbering the blocks from zero.
`eventually_centralizer_le` allows any distinct natural exponents $d_i$ in
place of $i$. Outside a finite set of $t$, the centralizer of the resulting
element in the ambient general linear group lies in the Levi.

Indeed, the $(i,j)$ block $M$ of a commuting matrix intertwines the two
scaled blocks. If $M\ne0$, then $M$ is an eigenvector of the endomorphism
$M\mapsto x_i M x_j^{-1}$ of the rectangular matrix space, with eigenvalue
$t^{d_j}/t^{d_i}$. There are finitely many eigenvalues. When $i\ne j$, each
yields only finitely many possible $t$, by the polynomial root bound. The
block multiplication calculation follows the entrywise argument of
`Langlands.BaseChange.LeviNormDescent`.

In characteristic zero, `Separated` says that the ambient centralizer of the
semisimple part is contained in the Levi. For $n>0$, applying the previous
argument to the semisimple part of $x^n$ with exponents $in$ proves
`eventually_separated_pow`. Every blockwise translation by $n$th roots of
unity gives the same power. Its semisimple centralizer before powering is
contained in that after powering. Thus the finite exceptional set works
simultaneously for every translate and its power.

`Grouping.compare_of_separated` applies this result in the limiting argument
of Mezo, *Comparisons of general linear groups and their metaplectic coverings
II*, §3, Lemma 3.3, p. 531. Assume primary blocks, a primitive $n$th root of
unity, Assumption 1 and the two limit formulas in the theorem. It suffices to
match the outer scalar sums on primary elements with separated power. The
proof applies this hypothesis to each inner translate of the perturbed point
and uses `Grouping.compare_limits`. The parameter filter can be any nontrivial
filter finer than the cofinite filter, for example a nontrivial punctured
neighborhood of one in a Hausdorff unit group. Separation allows nontrivial
unipotent parts within the individual blocks.
