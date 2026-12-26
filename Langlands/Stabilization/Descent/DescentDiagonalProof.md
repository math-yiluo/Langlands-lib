# Proof of the diagonal lifting step

`Langlands.Stabilization.Descent.descentDiagonal` proves
`DescentDiagonalStatement`, the choice of $\bar m$ and $\bar\alpha$ in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.7, p. 891. Write $S=G(\bar F)$, $A=G(\bar F\otimes_F\mathbb A_F)$,
$\iota:S\to A$ for the diagonal map, $Z$ for the centre of $S$,
$p:S\to S/Z$ and $P:A\to A/\iota Z$ for the quotient maps, and
$j:S/Z\to A/\iota Z$ for the map `DescentDiagonal.diagonal` induced by
$\iota$, so that $j\circ p=P\circ\iota$.

**The inverse cochain is a cocycle** (private lemma `inverse_cocycle`).
The hypothesis on $\beta$ says that
$P(\sigma(\beta(\tau)))\,P(\beta(\sigma))=P(\beta(\sigma\tau))$.
Inverting both sides, with the factors in reverse order, shows that
$c(\sigma)=P(\beta(\sigma))^{-1}$ satisfies
$c(\sigma\tau)=c(\sigma)\,\sigma(c(\tau))$. It is locally constant as a
composite of the locally constant $\beta$.

**The abstract lift** (private lemma `lift_inverse`). This lemma works
with any commutative square of equivariant homomorphisms
$j\circ p=P\circ\iota$ in which $\iota$ is injective, $p$ and $P$ are
surjective, every element of $\ker P$ is $\iota(z)$ for some
$z\in\ker p$, the orbit map $\sigma\mapsto\sigma(m)$ of every $m\in A$ is
locally constant, and `mapContinuousH1` of $j$ is surjective. By this
surjectivity the class of $c$ is the image of a locally constant class,
with a locally constant representative $d$ with values in $S/Z$. In the
Library's convention for `Endoscopy.TwistedConjugacy.H1`, equality of the
classes of $j\circ d$ and $c$ gives an element of $A/\iota Z$, written
$P(m)$ by surjectivity of $P$, with
$c(\sigma)=P(m)^{-1}\,j(d(\sigma))\,\sigma(P(m))$. Rearranging gives

$$
P(f(\sigma))=j(d(\sigma)),\qquad
f(\sigma)=m\beta(\sigma)^{-1}\sigma(m)^{-1}.
$$

For each $\sigma$, lift $d(\sigma)$ to $s\in S$. Then
$P(\iota(s)^{-1}f(\sigma))=j(p(s))^{-1}j(d(\sigma))=1$, so
$\iota(s)^{-1}f(\sigma)=\iota(z)$ with $p(z)=1$. Taking
$\alpha(\sigma)=sz$ gives $\iota(\alpha(\sigma))=f(\sigma)$ and
$p(\alpha(\sigma))=d(\sigma)$. Since $\iota\circ\alpha=f$, and $f$ is
locally constant because $\beta$ and the orbit map of $m$ are, injectivity
of $\iota$ makes $\alpha$ locally constant. Applying $p$ to the defect
$\alpha(\sigma)\sigma(\alpha(\tau))\alpha(\sigma\tau)^{-1}$ gives
$d(\sigma)\sigma(d(\tau))d(\sigma\tau)^{-1}=1$ by the cocycle law of $d$.

**The geometric case.** The theorem applies `lift_inverse` with
$p$ and $P$ the quotient maps by $Z$ and by `DescentDiagonal.center`,
which are equivariant for the actions given by `quotientAction`; the
square commutes by definition of `DescentDiagonal.diagonal`, and its
equivariance follows from `TwistedElliptic.Adelic.action_diagonal`.
An element of the kernel of $P$ is $\iota(z)$ with $z\in Z$ by definition
of `DescentDiagonal.center`. The diagonal map is injective by
`GroupScheme.CocharacterDatum.affineMap_injective` applied to the inclusion
$\bar F\to\bar F\otimes_F\mathbb A_F$ of the first tensor factor, which is
injective because $F\to\mathbb A_F$ is. The orbit maps in $A$ are locally
constant by `GroupScheme.TensorGaloisPoint.conjugate_isLocallyConstant`. Finally,
membership in $\iota Z$ and in $Z$ is read off as triviality in the
quotients by `QuotientGroup.eq_one_iff`, which turns the hypothesis on
$\beta$ and the conclusion of `lift_inverse` into the form of the
statement.
