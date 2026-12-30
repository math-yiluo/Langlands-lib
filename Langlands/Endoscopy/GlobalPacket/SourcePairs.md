# The GL inputs of the adjoint sign

`Langlands.Endoscopy.GlobalPacket.SourcePairs` specializes the [completed pair data](PairData.md) on the [elliptic blocks](Blocks.md). For a block with label $\mu_j$, `second` is a fixed class whose underlying cuspidal class is the arithmetic pullback $\mu_j^c$. The comparison `pull` is equality of actual GL classes. Consequently `pair x y` presents the pair $x\times y^c$. The condition `Used` is checked on $x,y$ before the pullback. Distinct blocks with the same cuspidal label and different Arthur lengths still require a pair.

* In Arthur's self-dual case $c=1$. The construction `ordinary` has `second` equal to the identity and `ordinary_factors` identifies its factors definitionally with `PairFactors.ofGL`.
* For the quasi-split unitary case use the nonidentity element $c$ of the quadratic extension in [Unitary.Datum](Unitary.md). Mok (5.8.4) acts over $E$ on rectangular matrices by $X\mapsto g_i X\,{}^t g_j^c$. Formula (5.8.5) thus gives the Rankin–Selberg input $\mu_i\times\mu_j^c$. The order of the automorphism group gives `conj_sq`. For any involution `second_dual` follows by using conjugate self-duality of `second y` and pulling the class back twice. Hence the second label represents $\mu_j^\vee$.

This is a construction of the local factor family given presentations and the indicated class map. The argument does not construct the local Langlands correspondence or compare the adjoint determinant with that family.

## Completed equation and places

`factors` evaluates [PairData.value](PairData.md) at $1/2$ and inherits its support bound. The lemma `root` identifies the product with the completed epsilon value. `Laws.interchange` is a local compatibility input. In the unitary case it compares the two orders at **conjugate places**, including the additive data. The equivalence `places` uses the pullbacks of both infinite and finite places. Reindexing the finite-support product proves global symmetry. At a split place $w\ne cw$, `split` computes the product on $\{w,cw\}$ as
$$
 \epsilon_w(\mu_i\times\mu_j^c)\,\epsilon_w(\mu_j\times\mu_i^c).
$$
It applies the reverse interchange to the second factor. `split_pair` specializes this to the two primes in `Datum.Split`. The formula concerns the indicated pair of places. There is no assertion of pointwise symmetry in $i,j$ at a single split place.

`PairData.Reflection` records a meromorphic function given by the original and contragredient completed Euler products, nonzero on a punctured neighborhood of $1/2$, together with the completed equation for the given choice. Equality of those continuations is a separate analytic input, as expected from simultaneous conjugation or self-duality. `Reflection.square` uses [transfer of the completed equation](../../Global/Factors/CuspidalPairCompletedEquationTransfer.md) and `PairData.reciprocal` twice with the same function to obtain the square law. This argument permits zeros and poles at the center. `signs` combines that law and global symmetry for use by [Epsilon](Epsilon.md) and [Selection](Selection.md).

## Character and dual conventions

`Datum.Traced` requires $\psi_E=\psi_F\circ\operatorname{Tr}_{E/F}$ on adèles and invariance of the adèlic trace. `Traced.conjugate` deduces invariance of the additive character. `AdditiveData` and the finite pair choices fix its components. The embedding sign $\kappa$ enters the block parity $\kappa(-1)^{N-1}$ and the restriction of $\chi_\kappa$ in `Datum`. The relation $\chi_\kappa^c=\chi_\kappa^{-1}$ gives `cancel_twist` in the two tensor slots. The completion maps give `Datum.finite_opposite` and `infinite_opposite`. These are scalar identities for the embedding character. The parity of a given GL label and compatibility with its local parameter require separate verification.

[Convention](Convention.md) distinguishes simultaneous dualization of the parameter from changing the Whittaker character at fixed parameter. For the former, `matched` assumes local transport to the matched classes at the transported places and derives the reciprocal root condition by permutation and the square law. The packet condition `Matching.LocalComparison` remains necessary to use `Matching.selected`, `selectedSp` or `selectedEven`. At fixed parameter the inverse-component condition of `Matching.same_parameter` uses the same root family on both sides. Simultaneous dualization in Appendix F does not justify dropping the conjugation of just the second input in (5.8.5).

## Sources

* Arthur, *The Endoscopic Classification of Representations*, §1.5 pp. 46–47 (1.5.6–7) and §4.6, for the ordinary comparison.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §2.5 pp. 34–35 (2.5.3–6) and §5.8 pp. 140–143 (5.8.4–5), (5.8.8–10), for the induced representation, its factors and the sign.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, p. 143 and Appendix F p. 220, for the block expression and comparison under duality.
