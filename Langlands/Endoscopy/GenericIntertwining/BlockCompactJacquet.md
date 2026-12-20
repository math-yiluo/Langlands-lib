# Jacquet evaluation on compactly supported scalar restrictions

In the nonarchimedean GL model, `BlockModels.cellRestriction` sends a section
$f$ of normalized induction to the function
\[
 n\longmapsto \omega(f(w^{-1} n))\,\chi(n)^{-1}
\]
on the upper radical of the reversed block shape. Here $w$ is the signed
relative long representative `BlockModels.long` and $\chi$ is the entrywise
Whittaker character. The evaluation uses `source`, whose effect on values is
`source_eval`. The measure on the radical is the entry product measure of
`jacquetCell`.

`JacquetFamily.integral_of_compactSupport` assumes a Jacquet family for the
Levi functional $\omega$ with this measure. If the displayed **scalar**
function has compact support, it is integrable and its ordinary integral equals
the value of that family on $f$. This holds at any parameter $s$, including
parameters outside the region of absolute convergence for general sections.
There is no assertion that a Jacquet family exists or that all sections have
compactly supported restriction.

This is a consequence of the continuation used for the Jacquet integrals in
AGIKMS v3, §1.8 and §2.1, specialized to the block model. It allows a comparison
of such integrals for two different block orders without requiring a common
region of convergence for general sections.

## Proof

Use the line $s+zd$ with $d_i=-i$ and extend the section keeping its maximal
compact restriction fixed. `cellRestriction_extend` writes the new integrand
as the original one times the Iwasawa twist evaluated at $w^{-1}n$. The
function of $z$ supplied by this twist is constant on each right maximal
compact coset of its group argument. It is entire, by the positive real bases
of the complex powers of the block determinant norms.

For the finite sum argument, `compactTwistIntegral` works on an arbitrary
space with measurable open sets. On the compact support, the locally constant
map sending $n$ to its entire weight $W_n$ has finite image. Choose $a$ in the
initial convergence region. On each fiber with weight $W$, multiply the
integrand at $a$ by $W(z)/W(a)$, which is defined since the weights are units.
This proves integrability at every $z$ and expresses the integral as a finite
sum of entire functions. The identity theorem in `JacquetCell.Continues.eval_zero`
identifies its value at zero with the continued evaluation. Injectivity of
restriction to the maximal compact recovers the given section there.
