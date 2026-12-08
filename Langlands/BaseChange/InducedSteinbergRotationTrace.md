# Induced Steinberg traces on rotation cosets

Let \(F\) be a \(p\)-adic field with uniformizer \(\varpi\). Take
\(r,e,s>0\), \(m=e s\), \(N=r m\), and \(d\in\mathbb Z\) coprime to \(e\).
Let \(\chi\) be an unramified character of \(F^\times\) whose value
\(z=\chi(\varpi)\) is a primitive \(r\)-th root of unity. Let \(P\) be the
standard parabolic of \(\mathrm{GL}_N(F)\) with \(r\) Levi blocks of size
\(m\). Give the standard maximal compact subgroups of the blocks and of
the ambient group Haar volume one.

For a block shape \(\alpha\) of \(s\), put \(C=(r\alpha)^e\), where
\(r\alpha\) scales each part by \(r\) and the superscript \(e\) repeats
the resulting shape \(e\) times. Write \(K=\mathrm{GL}_N(\mathcal O_F)\),
\(I_C\) for the corresponding parahoric, and \(\zeta\) for the Iwahori
rotation. `InducedSteinbergRotationTraceStatement` gives an irreducible
square-integrable Steinberg witness \(\mathrm{St}_m\) with regular elliptic
character value \((-1)^{m-1}\). The normalized induction of the admissible
block twists has trace

\[
\operatorname{tr}\!\left(i_P^{\mathrm{GL}_N(F)}
  \bigotimes_{j=0}^{r-1}(\chi^j\circ\det)\mathrm{St}_m\right)
  \left([K:I_C]1_{\zeta^{d r s}I_C}\right)
=
\begin{cases}
(-1)^{r m d s-d s}, & \alpha=(1)^s,\\
0, & \text{otherwise}.
\end{cases}
\]

## Proof

`inducedSteinbergRotationTrace` chooses the common Steinberg witness
using `steinbergRotationCosetTwist`. Each \(\chi^j\) is trivial on units,
so the same theorem gives admissibility and the rotation-coset trace for
each block. With column shape \((s)^r\), the nonzero block weights are
\(z^{j d s}(-1)^{(m-1)d s}\) at exponent \(d s\).

`rotationCosetTest_apply` identifies the ambient test in the induced
trace formula `distribution_normalizedProductInduced_rotationCoset`.
That formula multiplies the product of the block weights by the number
of tables with row sums \(r\alpha\), column sums \((s)^r\) and all entries
at most one. `rotationTraceTableCount` gives zero tables if \(\alpha\)
has a part larger than one, and one table if \(\alpha=(1)^s\).

In the singleton case the proof reindexes the product by
\(\mathrm{Fin}\,r\). Summing the exponents \(j\) shows that the product
of the powers \(z^j\) is \(z^{r(r-1)/2}\). For odd \(r\) the exponent is
a multiple of \(r\). For even \(r\), \(z^{r/2}\) squares to one and
primitivity forces it to be \(-1\). These cases give
\(z^{r(r-1)/2}=(-1)^{r-1}\). Raising to \(d s\) and multiplying the
Steinberg signs gives the exponent \(r(m-1)d s+(r-1)d s=r m d s-d s\).

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires et le lemme fondamental*, the ordinary trace calculation after
the invocation of Proposition V 6 in the proof of Lemma V 11, formula
(1) (printed p. 877). [Original paper](https://doi.org/10.4153/CJM-1991-049-5)
