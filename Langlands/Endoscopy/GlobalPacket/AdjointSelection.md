# The adjoint criterion on restricted packet occurrences

`Langlands.Endoscopy.GlobalPacket.AdjointSelectionStatement` asks for two specializations of `Adjoint.Comparison` and the rank-three calculation `Adjoint.ThreeTest`.

## The two specializations

Take [discrete blocks](Blocks.md), an actual `StandardModel.ParameterImage` with an adapted adjoint tensor basis, and the [block coordinates and local compatibility](AdjointBlocks.md). The [completed GL pair inputs](SourcePairs.md) carry the place interchange and certified reflection laws. Use the separate orthogonal central sign input on distinct odd-length blocks. Both branches use the original labels in the support test for the pair. The cases differ in the second GL argument and in the local matching.

| Setting | Pair used to define $C_{ij}$ | Local comparison on mixed rectangles |
| --- | --- | --- |
| Arthur | $\mu_i\times\mu_j$ | Ordinary tensor at the same place |
| Mok | $\mu_i\times\mu_j^c$ | Induced tensor over all places above the base place with the common induction constant |

Here $C_{ij}$ denotes the product at $1/2$. In the ordinary case `SourcePairs.pull` with the identity forces the second class to be the original one. In the unitary case `second_dual` with `Datum.conj_sq` identifies it with the contragredient. The traced additive character and the embedding sign are those of `UnitaryData.Compatible` and `UnitaryData.form`. Both primes over a split finite place occur, and the induction constant is one on a two-place fibre. See `SourcePairs.split` and `Datum.split_pair` for the two orientations. `Datum.cancel_twist`, `finite_opposite` and `infinite_opposite` describe cancellation of the two scalar factors from $\chi_\kappa$.

## Statement on the component group

For every vector $x$ and every actual lift $g$ acting by $(-1)^{x_i}$ on the corresponding standard summands, identify the determinant product `R.value g` on the symplectic adjoint summands of central root number $-1$ with the block character on the class of $x$. Identify the descended component value `R.epsilon (ψ.proj g)` in $\mathbb C$ with
$$
  \prod_{i:x_i\ne 0}\ \prod_{j\ne i} C_{ij}^{\min(d_i,d_j)}.
$$
The expression omits just the diagonal **index**. Blocks of different lengths with the same cuspidal label still contribute factors. The statement requires the multiplicity in the formula to be obtained from the weight data. `Model` contains neither a minimum formula for the number of columns nor a condition on the determinant character.

For each localization $D$ and each [restricted occurrence](Restricted.md) $\pi$, `SourceTest` compares the localized pairing on the central class of each legal vector with the source character on every lift. Under `Model.Presents` the lifts exist on the indicated domain and cover the components. The comparison uses that same $D$ and $\pi$ in [Selection](Selection.md).

* On all vectors it is equivalent to `Selected`.
* On the determinant kernel it is equivalent to `SelectedSp`. If the all-ones vector has odd determinant, this is also equivalent to the full test.
* When that determinant is zero, the test on the kernel is equivalent to `SelectedEven` on the connected even orthogonal quotient. In rows this permits one **common** determinant correction. If some total block degree is odd, the correction $a=1$ changes that row by $-1$. For example the two degrees $1,3$ give a nonzero determinant map whose kernel consists of the two constant vectors. Restriction then loses the distinction between the trivial and determinant characters. See [Examples](Examples.md).

The two comparisons in [Convention](Convention.md) have separate hypotheses. With simultaneous dualization of the parameter use `SourcePairs.matched` for the reciprocal roots and `Matching.LocalComparison` for the inverse component with its Whittaker correction. At fixed parameter use `Matching.same_parameter` with the inverse local character. The statement here compares the selection conditions before any Hilbert realization, copy count or exhaustion argument.

## The common twist in rank three

For $F=\mathbb Q$, $E=\mathbb Q(\sqrt{-7})$, use the unitary normalization of Conrey–Snaith (1.6–12). Away from the ramified prime the character on a principal ideal is $\chi((\alpha))=\epsilon_\alpha\alpha/|\alpha|$, where $\alpha^3\equiv\epsilon_\alpha\pmod{\sqrt{-7}}$. The normalization removes the extra norm power $1/2$ in (1.9). Conjugation fixes the residue and conjugates the unit complex factor, giving $\chi^c=\chi^{-1}$. On positive rational generators prime to seven the sign is the Legendre character modulo seven by (1.7–8), the quadratic character of the extension. Thus $\chi$ has negative conjugate parity and its square has positive parity. Use the square of the Hecke character on idèle classes, with its own local factors. No imprimitive even-power series is needed.

For $\kappa=+1$ the required total sign in dimension three is positive. The plane of length two reverses the negative parity of $\chi$ or $\chi^{-1}$, while length one preserves the positive parity of $\chi^2$ or $1$. The common twist $\eta=\chi^{-2}$ is unitary, conjugate inverse and trivial on the base. It takes $\chi[2]\boxplus\chi^2[1]$ to $\chi^{-1}[2]\boxplus 1[1]$. It cancels on the mixed tensor, since $\eta\eta^c=1$. On the nontrivial component the exponent is one. Conrey–Snaith (1.11) and (1.19) at $n=1,2$ give $W(\chi)=+1$ and $W(\chi^3)=-1$. Reindexing by conjugation gives $W(\chi^{-1})=W(\chi)$.

| Pair convention on the displayed labels | Before the twist | After the twist |
| --- | --- | --- |
| Conjugate the second factor | $W(\chi^{-1})=+1$ | $W(\chi^{-1})=+1$ |
| Multiply the unmodified labels | $W(\chi^3)=-1$ | $W(\chi^{-1})=+1$ |

`ThreeTest` formalizes the implication on Hecke characters given conjugate inversion, unitarity, the restriction of the square, the two root values and conjugation invariance at $\chi$. It does not construct the CM character or prove the analytic evaluations. This distinguishes an incompatible use of the printed ordinary product on Mok's labels. The test does not challenge the assertion about simultaneous duality in Appendix F.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, pp. 46–47, Theorem 1.5.2, (1.5.6–7), and pp. 214–216, Lemma 4.6.1 and (4.6.2–4).
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §2.4 (2.4.9–14), pp. 34–35, Theorem 2.5.2, (2.5.3–6), and pp. 140–143, (5.8.4–10) and Lemma 5.8.1.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, p. 143 for the trace convention and Appendix F p. 220 for the expression under simultaneous duality.
* Conrey and Snaith, arXiv:1212.2681v1, pp. 3–5, (1.6–12), (1.19) for the numerical inputs of the derived example.
