# The scalar problem for Clozel's extension

`Langlands.Endoscopy.Real.Unitary.ClozelScalarStatement` specializes the
normalization problem to an explicit minimal-type operator. It links
[UnitaryClozel](UnitaryClozel.md) and
[UnitaryNormalization](UnitaryNormalization.md) on a single realization of
standard discrete real unitary base change.

## One geometric multiplier

Let $N=n+1$, $p=\lfloor N/2\rfloor$, $q=N-p$ and $e=(-1)^{pq}$.
`ClozelExtension` uses `ClozelOperator` on the **same** smooth action as
`LinearSide`, requires agreement of the ordered weights, and takes a
bounded extension of the corrected operator $A_C$ through the given dense
injection. The comparison uses the proved involution and intertwining of
$A_C$. In particular, the operator includes the inverse compact central
factor in addition to the signed antidiagonal and compact intertwiner.

For this extension and a `NormTransfer` the target asks for $b\in\mathbb C^\times$
with both of the following properties.

* Each Artin row is $b$ times the corresponding norm row, coefficient by coefficient.
* The actual functional on smooth vectors satisfies
  $\ell(A_C v)=(e/b)\ell(v)$ for every $v$.

The second equation measures the comparison operator on a Whittaker
functional for the trace character. The first refers only to geometric
transfer with the fixed measures. Neither the packet nor a spectral transfer
identity enters this test. `clozelScalar_iff` proves equivalence with
`ScalarComparisonStatement` by taking $a=e/b$ in one direction and solving
$ab=e$ for $a$ in the other. `clozelSign` and `quasiSplitSign` agree by
definition. Existence of such a $b$ remains a mathematical problem for the
intended data. The statement makes no universal claim about arbitrary
models of the input structures.

## Passage from regular characters to distributions

`RegularComparison` requires Clozel's regular identity with the corrected
operator, stability of the sum of the ordinary densities on regular classes,
and the trace formulas against every test for this twisted density and each
packet occurrence. Integrability is included. The other values of the
twisted density family, at operators different from $A_C$, play no role.

`normDensity` uses `NormTransfer.norm_ae` to apply the regular identity
at the norm representative selected by the transfer. There is no need for
two choices of representatives to agree pointwise. Multiplication by $e$
recovers the pulled-back density from the twisted one since $e^2=1$, so
the tested pullback is integrable. Almost-everywhere equality then gives
the signed integral. `packetDensity` interchanges a finite sum and an
integral using the individual integrability hypotheses. `integrated` uses
these two facts and the independent integration property `NormTransfer.push`
to obtain `IntegratedComparison`.

`apply_reduction` specializes `NormalizationReductionStatement` **assuming**
that general implication, the scalar problem above and a stable descent of
the packet sum. It yields equality of `twisted` and `stable` in the exported
`LocalFormPair` and the character statement on matching tests. The bridge
constructs none of the packet, character densities, transfers or Whittaker
models. In particular the use of the regular formula does not equate the
minimal-type extension with the Whittaker extension.

## Sources and derivation

The scalar criterion combines the two changes of normalization with the
sign of the regular formula. It is derived from the following conventions.

* `clozel-1982-changement-base-temperees-reels`, Ch. 6, Proposition 6.6, p. 93, Ch. 7, pp. 102–104, Theorem 7.2 and pp. 107–109. SHA-256 `6d138d17889eb39fd8f5fbdd37f08d6dd58c8cfd36780711a68b37de613810f4`.
* `mok-1206-0882-v5`, pp. 39–42 and 45–49, (3.2.1)–(3.2.3) and Theorem 3.2.1. SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* `agikms-2410-13504-v3-pdf`, E.3, p. 199, and F.7, p. 212. SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* `arancibia-moeglin-renard-2018-paquets`, §11.5, p. 1088, footnote (2) on the minimal-type normalization. SHA-256 `bcfeb179c68178b3dc107558cf6ee46535bda814f6eaf86928e5df0a90d3c296`.
