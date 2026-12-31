# The split dihedral class comparison on product tests

`DihedralAgreementStatement` compares (3.3.9)–(3.3.10) in Arthur,
*The Endoscopic Classification of Representations*, §3.3, p. 143, with
the split type (a) multiplicity formula of Labesse and Langlands,
*L-indistinguishability for SL(2)*, pp. 762, 766, 773–775,
Proposition 6.7. The determinant subgroup is $\{1\}$ and the index
is one. The result combines `DihedralValidationStatement` and
`DihedralRestrictionStatement`, both explicit premises, with the
component lemmas of `ValidationLemmas`.

## Setting

Use an ordinary diagram with its inputs, a quasisplit component and
$t\geq 0$. The assertion supplies the expansions of the invariant
distribution, its stable residual and the lower stable distributions,
and the identity on unramified classes. Write $I,W,T$ for the
corresponding class forms.

At an admissible level, take a split $\mathrm{SL}_2$ class $c$ with
the two distinct inverse character classes of a quadratic norm-one
torus specified by `Pair`. Use the hypotheses of `DihedralValidation`
on the Galois realizations, ordinary fixed-radius expansion with
trivial height space and empty proper selections over $c$, coverage,
trace class and counting of the discrete spectrum. The local lists
are unitary and pairwise inequivalent at each place. Assume trivial
test symmetries, Haar calibration, local occurrences on each visible
part and `RealProducts` at one place. In addition assume the dense
restriction from $\mathrm{GL}_2$, the single projector and the
determinant translates of `DihedralRestriction`. These are conditions
on the lift and tests. The result does not construct the lift.

## Values

Only the two specified torus classes can contribute. For a product
test $u$ with local factors $h_v$ let $U$ be the product of the sums
of local traces and $A$ the product of the sums weighted by the local
signs. Omitted places have sign one. Write $\epsilon_b$ for the product
of signs of a tuple $b$. The label of an isotypic part is characterized
by visibility and occurrence of its local entries. Each positive tuple
has one such part of multiplicity one and each negative tuple has none.
The sum of multiplicity-space dimensions over the label is thus
$(1+\epsilon_b)/2$.

`Pair.Agreement` gives a matching test on the torus. For **every**
match $g$ there, write $s$ for the sum of the two inverse class
evaluations of $T$ at $g$. The identities are

$$
\begin{aligned}
 I_c(u)&=\sum_b\frac{1+\epsilon_b}{2}
                \prod_v\operatorname{tr}\pi_{v,b_v}(h_v)
          =\frac{U+A}{2},\\
 W_c(u)&=\frac U2,\qquad s=2A,\qquad
 I_c(u)=W_c(u)+\frac14s .
\end{aligned}
$$

The last coefficient is the actual endoscopic coefficient of the
chosen datum. The assertion evaluates the sum over the inverse pair
without prescribing the two summands separately.
