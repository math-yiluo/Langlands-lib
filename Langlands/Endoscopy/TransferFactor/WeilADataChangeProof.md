# Independence of $\Delta_0$ from the $a$-data

`Langlands.Endoscopy.TransferFactor.Weil.deltaZeroADataChange` proves
`Weil.DeltaZeroADataChangeStatement` from [WeilRelativeSteps](WeilRelativeSteps.md).
Fix quasi-split transfer data satisfying `Weil.IsQuasiSplitTransferData` and a
pair $(\gamma_H,\gamma_G)$ with $\gamma_G$ strongly regular. Suppose that a
choice $c$ and the choice obtained by replacing its $a$-data by $a'$ are both
admissible for this pair. Then their values of `deltaZero` agree.

This is the $a$-data step of Langlands and Shelstad, *On the definition of
transfer factors*, Math. Ann. **278** (1987), Theorem 3.7.A and the subsequent
remark (PDF pp. 28–29).

## The two changes

Write $R_H$ for the roots from $H$ inside the root system $R$ of $G$. Set
$$
  b_\alpha = a'_\alpha/a_\alpha,\qquad
  X = \prod_{\substack{O\text{ a Galois orbit in }R\setminus R_H\\ O=-O}}
       \chi_{\alpha_O}(b_{\alpha_O}).
$$
Here $\alpha_O$ is the representative `O.out` used by `aDataChangeFactor`.
Taking the same representatives in both computations gives the same unit
$X\in\mathbb C^\times$.

* **$\Delta_I$ gains a factor of $X$.** Following Lemma 3.2.C (PDF p. 23),
  [`deltaIValueADataChange`](WeilDeltaIValueADataChangeProof.md) takes a
  witness for an old value $v$ and produces a witness for $vX$ with the new
  data. The pairing calculation for Lemma 3.2.D uses a direct norm test and
  the coinvariants of a signed permutation lattice in place of the Shapiro
  argument. Asymmetric pairs give coboundaries, and roots in $R_H$ contribute
  $1$. For a symmetric orbit outside $R_H$ the quadratic restriction of the
  character gives $\chi_{\alpha_O}(b_{\alpha_O})$.
  [`deltaIADataChangeFromValue`](WeilADataChangeValueReduction.md) starts
  with the value selected by `deltaI` and applies
  [`deltaIChoiceValueEq`](WeilDeltaIComparison.md) to the new witness.
  Thus the new `deltaI` equals the old `deltaI` times $X$.
* **$\Delta_{II}$ gains a factor of $X^{-1}$.** In
  [`deltaII_aDataChange`](ADataChangeReduction.md), as in Lemma 3.3.C
  (PDF p. 24), changing the denominator of the root argument multiplies it
  by $b_\alpha^{-1}$. The character term acquires the factor
  $\chi_\alpha(b_\alpha)^{-1}$, with a zero argument still giving zero.
  Opposite asymmetric orbits cancel by Galois equivariance,
  $b_{-\alpha}=b_\alpha$ and $\chi_{-\alpha}=\chi_\alpha^{-1}$.
  The symmetric orbits give precisely $X^{-1}$.

## The product

[`deltaZeroADataChangeReduction`](WeilADataChangeReduction.md) unfolds
[`deltaZero`](Relative.md). Its last three terms agree by definition.
$\Delta_{III_1}$ uses the same torus, points and $s_T$.
$\Delta_{III_2}$ uses the same based root data, Weil characters, dual
data and point image. $\Delta_{IV}$ uses the same torus inclusions,
embedding, point and absolute value. None of these arguments changes
when updating `c.aData`. In the product of the five terms, `Units.mul_inv`
gives $XX^{-1}=1$ in $\mathbb C$ after coercion. This proves equality
without dividing by any transfer factor.
