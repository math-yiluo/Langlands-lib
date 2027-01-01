# Change of variables for the Jordan dilation

Fix an infinite place $w$ of multiplicity $m$ and write $P$ for the
projection of the adeles to its completion. Let $D(z)$ equal $z$ in
that coordinate and one everywhere else. The two cutoffs for a continuous
compactly supported complex function $f$ on the adeles are
$$
Q_R(z,x)=\mathbf 1_{\|z\|<1,\ \|P x\|<R} f(D(z)x),\qquad
G_R(z,y)=\|z\|^{-m}\mathbf 1_{\|z\|<1,\ \|P y\|<\|z\|R} f(y).
$$
The first integrand `jordanDilationCut` uses the dilation from
`jordanArchPrimitive` with an additional bound on the original coordinate.
The second, `jordanAnnulusCut`, is its transform under $y=D(z)x$.
The value at $z=0$ uses the convention $0^{-1}=0$.

For any additive Haar measures on the two spaces, both integrands are
integrable. `integral_jordanDilationCut` equates their iterated integrals
with $z$ integrated first. To bound the support of $Q_R$, the proof recovers
$x$ from $y$ and $P x$ by replacing the selected coordinate of $y$.
This confines the original integrand to a compact set even near $z=0$.
For each $z\ne0$, `integral_jordanDilation` computes the Jacobian from
`addEquivAddHaarChar_mulLeft_eq_full` and `jordanArchNorm`. Applying this
change of variables to norms gives integrability of $G_R$ by the product
integrability criterion. Applying it to the values and using Fubini twice
gives the identity. The single dilation parameter zero has measure zero.

The auxiliary `ae_infiniteProjection_ne_zero` proves that $P x$ is nonzero
almost everywhere as well. It inserts a variable at $w$, uses the absence
of atoms there, interchanges the two almost-everywhere quantifiers and
translates the adelic measure back.
