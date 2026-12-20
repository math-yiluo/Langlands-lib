# Archimedean epsilon products and the complex over real lambda factor

`ArchimedeanProductStatement` specializes the two local constant calculations
in the proof of Lemma A.6.1 of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Appendix A.6, pp. 154–156. The statement uses the explicit archimedean
normalizations in `Langlands.LocalFactor.ArchimedeanScaling` and the lists
of blocks of `Langlands.LocalFactor.ArchimedeanPresentation`.

Let $a$ be the scalar of the additive character and $c>0$ the Haar scale in
these conventions. For a complex list take $c=\|a\|$ (Euclidean norm), and
for a real list take $c^2=|a|$. For either list $X$, the formula is
$$
 \epsilon(X,a,c,s)\epsilon(X^*,a,c,1-s)=\prod_{x\in X}\det(x)(-1).
$$
The product counts all entries with multiplicity. On characters, $X^*$ uses
pointwise inverses, with the exponent negated. On an induction from the
complex Weil group, `dualRealBlock` inverts the inducing character, including
in weight zero. The induced determinant is sign times the restriction of
that character. The formula is stated directly on block lists and extends
the calculation at $s=1/2$ to all $s\in\mathbb C$. It does not include a
classification of parameters or independence of a choice of presentation.

For real $a$ and any $c>0$, `complexRealLambda` divides the induced epsilon
of the trivial complex character by its complex epsilon, both at $1/2$,
using the image of $a$ in $\mathbb C$ and Haar scale $c^2$ upstairs. The
quotient equals $i\operatorname{sgn}(a)$, so its square is $-1$ and its
fourth power is $1$. The same quotient relates the induced and complex
epsilon factors for every inducing character and every $s$. The phase here
uses the Library's Fourier convention. Only its square and fourth power
enter the comparison with the pinned Weil determinant.
