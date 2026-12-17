# The scalar before global cancellation

`Langlands.Endoscopy.Real.mezoProduct` proves
[`MezoProductStatement`](MezoProductStatement.md). In the direction of
AGIKMS §E.3, p. 197, the normalized twisted character is a scalar times
the stable product pulled back by transfer. The proof gives the scalar
and a test on which the stable pullback is nonzero. The global argument
of Lemma E.3.1, pp. 198–199, that the scalar is one lies beyond this
local comparison.

Write $T$ for Artin transfer, $M$ for Mezo transfer, $q$ for the
descended auxiliary packet integral and $N$ for the trace with the
Whittaker operator $W$. For $P=\texttt{pair}\ R\ J\ E$ and an available
twisted test $f$, the two forms are

$$
 P.\mathrm{twisted}(f)=N(f),\qquad
 P.\mathrm{stable}(f)=S(T[f]),\qquad S=\eta^{-1}q.
$$

Here $[f]$ is the orbital class of $f$. The three units and the remaining
spectral coefficient enter in different places.

| Symbol | Lean field | Convention |
| --- | --- | --- |
| $\eta$ | `J.scale` | The auxiliary packet integral on a product test is $\eta$ times the product of the two stable values. |
| $\gamma$ | `R.ratio` | Each Mezo row equals $\gamma$ times the Artin row in common orbital coordinates. |
| $a$ | `E.scale` | The intertwiner at $k=\texttt{E.k}$ is $U_k=aW$. |
| $D_k$ | `F.Δ E.k` | This is the spectral weight at the selected index. Its nonvanishing requires proof. |

## Geometric and spectral comparisons

`Mezo.Transfers.mezo_eq_smul` proves $M=\gamma T$. Choose a representative
of a source class and evaluate the two candidate values in each selected
regular coordinate. The matching equations express these evaluations by
`Matching.row`. This row is a linear combination of orbital forms, linear
in its finitely supported coefficients. Thus `R.convert` gives equality
of the evaluations. `Matching.Determines.eq_of_eval_eq` then gives equality
of the target classes. The Artin row uses zero off the norm correspondence
and $\epsilon(\Delta_I^{\rm new}\Delta_{III})^{-1}\Delta_{II}\Delta_{IV}$
on matching pairs, as in `ArtinFactors.value` and AGIKMS §F.7, p. 212.
The proof uses the supplied conversion after all changes of orbital
measures have been incorporated.

`Mezo.Isolated.trace_eq_smul` proves $\mathrm{trace}_k=aN$. For fixed $f$,
let $A_U$ and $A_W$ be the trace-class operators in `F.computes` and
`E.computes`. In the vector integral with right factor $U_k$, the vector
$x$ contributes $U_k x=W(a x)$. Evaluating the second integral at $a x$
therefore gives $A_U x=A_W(a x)=a A_W x$. Both use the same measure.
Operator extensionality and `operatorTrace_smul` give the trace equality,
with no complex conjugation. Since `E.off` makes every weight away from
$k$ zero, `Finset.sum_eq_single_of_mem` now gives

$$
 \sum_j D_j\,\mathrm{trace}_j(f)=(D_k a)N(f).
$$

For each $f$ choose a representative $g$ of $M[f]$ by surjectivity of
the target class map. Linearity of $q$, `J.descends` and the equality in
`TemperedSum` give, in order,

$$
  (\eta\gamma)S(T[f])=q(M[f])=I(g)
  =\sum_j D_j\,\mathrm{trace}_j(f)=(D_k a)N(f),
$$

where $I$ is `Auxiliary.integral`. This calculation needs no linear
choice of representatives and makes no division by $D_k$.

## Detection and uniqueness

The proof treats both alternatives of `Detects`.

* If $D_k\ne0$ and $N(f_0)\ne0$, the last expression is nonzero at
  $f_0$, so $S(T[f_0])\ne0$.
* The second alternative supplies a tensor sum $z$ with
  $d.\mathrm{tensor}(z)\ne0$ and a preimage $f_0$ of $j(z)$ under
  $f\mapsto T[f]$, where $j$ is `D.includeTensor`. On pure tensors
  `J.pure` cancels the factor $\eta^{-1}$ in $S$. `TensorProduct.ext'`
  gives $S\circ j=d.\mathrm{tensor}$ on the entire algebraic tensor
  product. Thus $S(T[f_0])\ne0$, and the displayed equality forces
  $D_k\ne0$. Density and uniqueness of a continuous extension are
  unnecessary for this evaluation.

In both cases $f_0$ witnesses `P.HasNonzeroTest` on the original space
of twisted tests. Cancelling $D_k a$ pointwise gives the linear map identity

$$
  P.\mathrm{twisted}=c\,P.\mathrm{stable},\qquad
  c=\frac{\eta\gamma}{D_k a}\ne0.
$$

If $b$ gives the same identity, evaluation at $f_0$ and cancellation of
$S(T[f_0])$ give $b=c$.

## What an application to real groups must supply

* Identify the two discrete factors, the Weil sections, the chosen
  embeddings and their admissible tempered images, the packets and their
  stable forms. Realize the test spaces and tensor map with the required
  restrictions and density. Establish convergence, central character
  compatibility, stable descent and the product measure comparison for
  the auxiliary integral on the central quotient.
* Construct both transfers with the chosen pinning, additive character,
  norm correspondence, regular class lists and compatible quotient
  measures. Verify determination by the selected regular coordinates
  and one common row ratio $\gamma$ in the corrected Artin convention.
* Establish `TemperedSum` for these data on all transferred representatives.
  Its direction follows Mezo, Theorem 6.7, with the auxiliary integral
  on the left. This use requires identifying the character functions,
  spectral weights and trace-class realizations, isolating the index $k$
  and comparing its operator on the same Hilbert model with the
  Whittaker-normalized extension.
* Establish one of the two detection hypotheses on the available tests.
  A nonzero stable distribution on the target alone need not be nonzero
  on the transfer image. Mezo §6.4 also explains how all spectral weights
  can vanish in the absence of norms.

## Sources

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§E.2–E.3, pp. 197–199 and §F.7, p. 212. `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* Mezo, *Tempered spectral transfer in the twisted endoscopy of real groups*, 2014 version, §6.4 and Theorem 6.7, p. 36. `mezo-tempered-spectral-transfer-2014-pdf`, SHA-256 `456012d8a1108939d6d5bf029d7fa263a5936d84fe47468edead73e3947f9d50`.
