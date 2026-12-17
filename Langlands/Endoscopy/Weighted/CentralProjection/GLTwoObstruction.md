# The scalar summand of a regular split GL₂ element

`Langlands.Endoscopy.Weighted.CentralProjection.GLTwoObstructionStatement`
is a derived test of the scope of Waldspurger §5.7. It states the matrix
obstruction underlying the example in
[the comparison of weighted fundamental lemmas](../../../../notes/endoscopy/weighted-fundamental-lemma.md).

## Matrix assertion

Write $v$ for Lean's multiplicative valuation on a field $F$. Assume $v(2)=1$
and $0<v(\pi)<1$. Thus in the local application the residue characteristic
is odd and one can take any uniformizer. In additive order notation the
conditions read $\operatorname{val}(2)=0$ and
$0<\operatorname{val}(\pi)<\infty$. Set

$$D=\operatorname{diag}(1,-1),\qquad Y=\pi^{-1}I+D.$$

The target gives distinct diagonal entries for each matrix, trace zero for
$D$, $Y-\tfrac12\operatorname{tr}(Y)I=D$, and $v(\operatorname{tr}(Y))>1$.
No $g^{-1}Yg$ for $g\in\mathrm{GL}_2(F)$ belongs to the integral matrices.
In contrast $D$ is integral and $g^{-1}Dg$ is integral whenever both $g$ and
$g^{-1}$ are integral. Integrality uses `IntegralMatrixReduction.IsIntegralMatrix`,
the entrywise test $v(a_{ij})\leq1$. The reason is that the trace $2/\pi$
is invariant under conjugation, whereas the trace of an integral matrix is
integral. The last assertion uses closure of integral matrices under products.

## Comparison with the printed lemma

Use a characteristic-zero nonarchimedean local field, $p>N(G)e_F+1$ and
$p$ odd, split $G=M=\mathrm{GL}_2$, trivial datum, identity twist, trivial
character, and the standard hyperspecial subgroup. Both matrices are regular
semisimple because the two eigenvalues differ by $2$. The derived simply
connected group is $\mathrm{SL}_2$. The Lie projection with kernel the
scalar matrices is precisely subtraction of half the trace times $I$.
The lattice after projection is $\mathfrak{sl}_2(\mathcal O_F)$.

In each full Levi the parameter quotient is trivial, so the recursion gives
$s=r$, and the weight in dimension zero is one. The transfer factor for the
trivial datum gives the stable sum with unit coefficients. Here the split
eigenvalues give a single rational class on each side, by taking an ordered
eigenbasis and, for $\mathrm{SL}_2$, rescaling one vector to arrange determinant
one. On the original side the §3.6 integrand vanishes everywhere. On the
projected side it is one on the image of $\mathrm{SL}_2(\mathcal O_F)$ in
the left quotient by the diagonal torus. That image is nonempty and open,
so has positive quotient Haar measure. The discriminant is nonzero on both
sides. In fact integrality of a conjugate of $D$ makes the projectors
$(I\pm g^{-1}Dg)/2$ integral. Their images split the standard lattice into two
free lines, giving an integral eigenbasis of determinant one and hence support
on that compact image. This orbital interpretation is a paper argument.
The Lean statement here addresses only the matrix assertions.

The unrestricted wording on pp. 157–158 allows this $Y$. The positivity
condition of §4.1 fails even on the determinant character, whose differential
is trace. The example therefore leaves open the two uses on p. 172 with
topologically nilpotent arguments. The author's erratum inverts the index
on p. 140 and amends the calculation on pp. 171–172 to preserve (21).
The central lattice restriction discussed here is a separate observation.

## Sources

* J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
  `waldspurger-2009-twisted-weighted-fl`, SHA-256
  `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
  pp. 106, 119–124 (§2.1 and §2.4 for the field, data and measure choices),
  pp. 136, 138–139 (§§3.1, 3.4, 3.6), p. 141 (§4.1), pp. 144–146 (§4.4),
  pp. 157–158 (§5.7 and §6.1), p. 172 (§6.3 after (21)).
* J.-L. Waldspurger, *Errata*, 3 November 2009,
  `waldspurger-2009-errata-pondere-tordu`, SHA-256
  `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`, §1 p. 1.
