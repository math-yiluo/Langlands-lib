# From absolute roots to the target-side Tits factor

`Langlands.Endoscopy.ClassicalTits.compatibility` proves
[`CompatibilityStatement`](TitsCompatibility.md). Write $a,b$ for the two
signed permutations in order of application, $N(a)$ for `matrix k K a` and
$T_x(t)$ for `torus k K x t`. The proof identifies the integral exponent
in the [matrix product law](TitsMatrixProof.md) and moves the corresponding
diagonal matrix to the left of $N(ba)$.

## Exact root and coroot rescaling

Write $P_k$ for `positive k n`, the positive coroots. The positive roots
are $P_{k^\vee}$, where `Kind.dual` exchanges B and C. For $r\in P_k$,
`Coroot.positive_pair` uses the four shapes of `Coroot.positive_iff` from
[TitsCentralLatticeProof](TitsCentralLatticeProof.md) to find $s\in P_{k^\vee}$.

| $r$ | $s$ | $r\cdot r$ | $s\cdot s$ |
|---|---|---|---|
| $e_i-e_j$, $i<j$ | $e_i-e_j$ | 2 | 2 |
| $e_i+e_j$, $i<j$ | $e_i+e_j$ | 2 | 2 |
| $2e_i$ | $e_i$ | 4 | 1 |
| $e_i$ | $2e_i$ | 1 | 4 |

The second row occurs outside type A. The last two occur for $k$ of
types B and C respectively. In each row the pairing is $r\cdot s=2$ and

$$ (r\cdot r)s=2r,\qquad (s\cdot s)r=2s. $$

The same equations hold for $(-r,-s)$. The two nonzero squared lengths
therefore divide the respective numerators exactly in every coordinate.
This proves `counterpart r = s` and `counterpart s = r` on either sign,
including the negation identity. A signed permutation $g$ preserves the
squared length by reindexing the sum of squares. Applying $g$ to the first
equation thus gives `counterpart (g.act r) = g.act s`. This argument works
even if $g$ does not preserve $P_k\cup(-P_k)$.

## Two changes of index

A vector $r$ lies in `returning k a b` when $r,-ar,ba r$ all lie in $P_k$.
By the preceding identities, their counterparts are $s,-as,ba s$, all in
$P_{k^\vee}$. Applying the same argument in the dual kind gives the inverse
map. This proves both finite-set image identities, for positive vectors
and for returning vectors. Involutivity gives injectivity on the summation
set, so `Coroot.defect_eq_sum_counterpart` yields

$$ x=\operatorname{defect}(k,a,b)
    =\sum_{\alpha\in P_{k^\vee},\;-a\alpha,\,ba\alpha\in P_{k^\vee}} \alpha^\vee. $$

For the second change of index, set $y=ba r$. The three tests for the
reversed path are membership of $y,-b^{-1}y,a^{-1}b^{-1}y$ in $P_k$.
These are the same three vectors in reverse order. The inverse substitution
is $r=a^{-1}b^{-1}y$. Consequently `Coroot.image_returning_comp` identifies
the two sets via $ba$. Additivity and injectivity of the signed action give
`Coroot.act_defect`, the lattice equality

$$ ba x=\operatorname{defect}(k,b^{-1},a^{-1}). $$

## Transporting the diagonal matrix

Let $a$ be valid and let $d$ denote `row k a c`. In column $c$ of $N(a)$
the only possible nonzero entry lies in row $d$. The weight of $a x$ there equals that
of $x$ in column $c$ (`exponent_act_row`). For an initial column $i$ the
weight is $x_i$. A flip both negates the transported coordinate and sends
the column to the paired row, whose weight takes the opposite sign. The
same two signs cancel for a paired column of weight $-x_i$. Type A allows
no flips. The middle column in type B is fixed with weight zero.

Right multiplication by $T_x(t)$ scales column $c$, and left multiplication
by $T_{a x}(t)$ scales row $d$ by the same scalar. This proves
`matrix_mul_torus` for any field, lattice vector and unit. Over a field of
characteristic zero, `matrixProduct` for valid $a,b$ and the same transport
identity for the valid composite $ba$ now give

$$ N(b)N(a)=N(ba)T_x(-1)
   =T_{ba x}(-1)N(ba)
   =T_{\operatorname{defect}(k,b^{-1},a^{-1})}(-1)N(ba). $$

## Conventions

The source exponent is $\lambda^\vee(w_2,w_1)$ with $w_1=a,w_2=b$ in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, Appendix A.6, p. 153
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The left factor uses the ordering $\theta_1=b,\theta_2=a$ of Langlands and
Shelstad, *On the definition of transfer factors*, §2.1, Lemma 2.1.A,
pp. 8–9 of the retained PDF (`langlands-shelstad-1987-definition-transfer-factors`,
SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).
The comparison here concerns the explicit split matrices and the integral
lattice. Identifying these matrices with products along reduced expressions
is a separate assertion.
