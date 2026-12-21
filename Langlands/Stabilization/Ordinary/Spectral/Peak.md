# A polynomial peaking on a common fibre

Arthur, *A stable trace formula III. Proof of the main theorems*, §4,
p. 49, uses a multiplier whose transform is in $[0,1]$ on the strip and
equals one exactly on the chosen Weyl orbit. Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
chapter 2, Lemma 15.2, p. 182, use bounded transforms separating this
orbit and polynomials in their values. `Multiplier.exists_peak` gives a
construction of the polynomial for complex coordinates.

Let $A$ be a complex vector space of functions on $X$, closed under
pointwise multiplication and conjugation. Let $P_i\in A$ be a finite
family of bounded functions whose tuple of values at $\nu$ is nonzero.
Then there is a function $\beta:X\to[0,1]$ with complexification in $A$
such that
$$
 \beta(x)=1\quad\Longleftrightarrow\quad
 P_i(x)=P_i(\nu)\quad\text{for every }i .
$$
This uses no unit in $A$. For the multiplier application, $X$ is the
strip of Hermitian parameters and $A$ is intended to consist of
restrictions of Fourier–Laplace transforms of invariant smooth compactly
supported tests. The theorem only uses the stated algebraic properties.

Write $D(x)=\sum_i|P_i(x)-P_i(\nu)|^2$ (`distanceSq`) and
$d=\sum_i|P_i(\nu)|^2>0$. If $|P_i|\le B_i$, take
$M=d+\sum_i(2B_i)^2$, so $0\le D(x)\le M$. Put
$u(x)=1-D(x)/M$ and $b=1-d/M$. Since $0\le b<1$, take a positive
integer $n$ with $b^n<1/2$. The polynomial is
$$
 \beta(x)=\left(\frac{u(x)^n-b^n}{1-b^n}\right)^2 .
$$
For $D(x)=0$ this is one. Otherwise $0\le u(x)<1$, so the fraction is
strictly between $-1$ and $1$. To see membership in $A$, expand the
squares in $d-D(x)$. The constant terms cancel and every remaining
summand belongs to $A$. Thus $u-b\in A$. Multiplication, addition and
scalar multiplication give $u^n-b^n\in A$ by induction, hence also
$\beta\in A$ after complexification.

Constructing bounded transforms that separate the orbit, checking the
algebra properties for their test space and estimating the growth of
supports of convolution powers are separate steps.
