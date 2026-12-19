# Haar measure under a map that is triangular along a filtration

`UnipotentBijectionStatement` is the abstract change of variables behind the
step $u\mapsto N$ in Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §4.4, p. 146. There, for $Z=l^{-1}a^{-1}X_{SC}al$ in the Levi Lie
algebra and $u$ in the unipotent radical $U_{Q_L}$, the text puts
$N=u^{-1}Zu-Z$. It uses that $u\mapsto N$ is a bijection from $U_{Q_L}$ onto
$\mathfrak u_{Q_L}$ and that $du$ corresponds to a constant multiple of $dN$.

## Statement

Let $F$ be a nonarchimedean local field and $V$ a finite-dimensional
$F$-vector space with its module topology, its Borel $\sigma$-algebra and an
additive Haar measure $\mu$. Let
$$
 V=W_0\supseteq W_1\supseteq\cdots\supseteq W_r=0
$$
be a decreasing family of subspaces indexed by $\mathbb N$ (`W`, with
`W 0 = ⊤`, `W r = ⊥` and `Antitone W`; so $W_i=0$ for $i\ge r$). Let
$A:V\to V$ be an injective linear map with $A(W_i)\subseteq W_i$ for all $i$.
Let $\Phi:V\to V$ be measurable and triangular with linear part $A$:
$$
 \Phi(y+w)-\Phi(y)-A w\in W_{i+1}\qquad (i\in\mathbb N,\ y\in V,\ w\in W_i).
$$
Then $\Phi$ is bijective and
$$
 \Phi_*\mu = |\det A|_F^{-1}\,\mu ,
$$
where $|\cdot|_F$ is `LocalField.residueNormalizedAbsoluteValue F`, the
absolute value normalized by the residue field cardinality, and the factor is
`ENNReal.ofReal` of the real number $|\det A|_F^{-1}$. Equivalently, for every
measurable $f\ge 0$,
$\int_V f(\Phi(y))\,d\mu(y)=|\det A|_F^{-1}\int_V f\,d\mu$.

The map $\Phi$ need not be additive or continuous. Only measurability and
the triangularity condition are assumed.

## Mathematical origin

*Bijectivity.* Since $V$ is finite-dimensional and $A$ is injective and
preserves each $W_i$, $A$ maps every $W_i$ onto itself. If
$\Phi(y)=\Phi(y')$ and $w=y'-y\in W_i$, then $Aw\in W_{i+1}$, so
$w\in W_{i+1}$. By induction $w\in W_r=0$. For surjectivity, given $v$,
suppose $v-\Phi(y)=e\in W_i$, and put $y'=y+A^{-1}e$. Then
$v-\Phi(y')\in W_{i+1}$. After $r$ steps one reaches $v=\Phi(y)$.

*Measure.* Put $\Psi=A^{-1}\circ\Phi$. It is triangular with linear part the
identity. It suffices to show that $\Psi$ preserves $\mu$. The formula
$\mu\circ A^{-1}=|\det A|_F^{-1}\mu$ for linear automorphisms
(`Langlands.HarmonicAnalysis.map_linearEquiv_addHaar`) then gives the factor.
Preservation of $\mu$ follows by induction on $r$. Choose a complement $C$ of
$W_1$ and write $V=C\times W_1$. In these coordinates
$\Psi(c,w)=(c+c_0,\ g_c(w))$, where $c_0$ is the $C$-component of $\Psi(0)$
and each $g_c$ is a triangular map of $W_1$ with linear part the identity,
for the filtration $(W_{i+1})_i$. By induction each $g_c$ preserves the Haar
measure of $W_1$. Then Fubini's theorem shows that $\Psi$ preserves the
product Haar measure, which is a multiple of $\mu$.

## Application in the text

Let $\mathfrak n=\mathfrak u_{Q_L}$ and let $Z$ lie in the Levi Lie algebra
with $\operatorname{ad}Z$ invertible on $\mathfrak n$. Filter $\mathfrak n$ by
its lower central series, or by the weights of the cocharacter defining
$Q_L$. Identify $U_{Q_L}(F)$ with $\mathfrak n$ by an exponential or a
product of root-group coordinates under which Haar measures correspond. Then
$u\mapsto u^{-1}Zu-Z$ becomes a map $\mathfrak n\to\mathfrak n$ that is
triangular with linear part $\operatorname{ad}Z|_{\mathfrak n}$, up to sign.
The statement gives the bijection $U_{Q_L}\to\mathfrak u_{Q_L}$ and the
factor $|\det(\operatorname{ad}Z|_{\mathfrak u_{Q_L}})|_F^{-1}$ relating $du$
and $dN$. The text calls this factor the Jacobian, and
`Langlands.Endoscopy.Weighted.LeviDiscriminantStatement` rewrites it as
$|D^{L}(Z)|^{1/2}|D^{G}(Z)|^{-1/2}$. Neither the identification of
$U_{Q_L}(F)$ with $\mathfrak n$ nor the triangularity of the conjugation map
is part of this statement.
