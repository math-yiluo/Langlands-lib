# Integral Lang equations for restricted products

The coset calculation in `FrobeniusCosets` requires Lang solutions inside the
integral subgroup. `LangSubgroup` packages a group endomorphism $F$, a
subgroup $L$ mapped into itself, and solvability of $aF(b)=b$ in $L$ for all
$a\in L$. Set $K=L^F$. Given the equivariant embedding $e$ of a
`FrobeniusCentralizer`, `cosets` uses $K$ as the level subgroup.
`exact_lift` applies `Cosets.existsUnique_exact`. If
$gL=e(t)F(g)L$, there is exactly one $xK$ above $gL$ satisfying
$e(t)F(x)=x$. Indeed the Lang equation corrects $g$ on the right, and two
corrected representatives in the fibre differ on the right by an element of
$L$ fixed by $F$.

For a family $(G_i,L_i,F_i)$, `restricted` gives these data on the restricted
product with respect to $L_i$. Stability of each $L_i$ makes componentwise
Frobenius preserve the restriction at almost all indices. The integral
subgroup is the entire product of the $L_i$. Choosing a Lang solution in
every $L_i$ gives an integral adele, since it is integral everywhere.
`mem_restricted_fixed` identifies the new fixed level with the product of
the fixed levels. In particular `exact_lift` applies to this restricted
product for any such equivariant embedding.

`completed` supplies local data for a smooth integral model with connected
special fibre over a nonarchimedean local field. The group consists of points
after base change to the completion of the maximal unramified extension. The
endomorphism is rational conjugation for the completed action of a lift of
geometric Frobenius. Preservation of the integer ring by
`completedFieldAut_integer` implies stability of the model points by
`mem_baseChange_integralPoints_rationalConjugate_iff`. The equation in the
integral subgroup is `Ngo.Counting.completedLang` at exponent one.
