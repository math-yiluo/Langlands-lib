# Proof of the classical derivative strings

The theorem `hntChains` proves `HNTChainsStatement`. Its two hypotheses `MixedPointsStatement` and `HNTRunsStatement` supply the GL side; the derivative criterion `DerivativeSystem.Criterion` and the relation of a `Link` transport it to the classical side.

## One GL derivative

The private lemma `plain` applies `MixedPointsStatement` at the coordinate $y+1$ with no added points ($r=0$), in its clause for an earlier coordinate, here $y$. For every multisegment $a$ it gives `Highest` at $y$ with order the number of unmatched endings of $a$ at $y$ and result `leftDerivative a y`.

## Following a block down a gap

The private lemma `strings` is an induction on the number $l$ of steps. Its data are a `Link` relating $a$ and $\sigma$, a length $d\ge 2l$ with $2(x+y)+d=1$, comparison allowed at every length in $(d-2l,d]$, the multiplicity $k>0$ of $(b,d)$ in the parameter of $\sigma$ (required only when $l>0$), and no length of $b$ strictly between $d-2l$ and $d$. It concludes that a nonzero chain of $l$ full derivatives from $d$ for $\sigma$ implies `Orders k l a y`, and that `Run k l a y` implies that this chain is nonzero.

In the step, the parameter rule `Criterion.param_deriv` writes the parameter after the full derivative at $(b,d)$ through `lowerBlocks`: the $k$ copies of $(b,d)$ move to $(b,d-2)$, where the gap hypothesis says no block was present, so the multiplicity there is again $k$ and the gap becomes $(d-2l,d-2)$. The field `step` of the `Link`, applied with the derivative from `plain`, says that the classical derivative is nonzero exactly when the GL order equals $k$, and relates its result to the GL result. Hence a nonzero chain forces the order $k$ at $y$; conversely the head given by the run has order $k$, so the classical derivative is nonzero. In both directions the induction continues at length $d-2$ and coordinate $y+1$.

## The two strings

Fix $b,n,\sigma,\tau,a,c$ with $0<n$, $2(x+c)+n=1$ and the parameter of $\tau$ equal to that of $\sigma$ plus two copies of $(b,n)$.

For the first assertion, suppose $(b,n+2l)$ occurs for $\sigma$ with no length strictly between $n$ and $n+2l$, and let $k$ be its multiplicity. Start at the coordinate $c-l$, for which $2(x+c-l)+(n+2l)=1$. The first conclusion of `strings` for $\sigma$ gives `Orders k l a (c-l)`. The first assertion of `HNTRunsStatement`, whose condition $y+l\le c$ holds with equality, gives `Run k l (a + doubled c (n/2)) (c-l)`. For $\tau$ the multiplicity of $(b,n+2l)$ is still $k$ when $l>0$, and the added blocks have length $n$, so the gap persists; the second conclusion of `strings` for $\tau$ gives the chain.

For the second assertion, with $l\le\lfloor n/2\rfloor$ and no old block over $b$ of length above $n-2l$, take $y<c+l$ and put $e=n-2(y-c)$. Then $e>n-2l$, $e\ge 2$ and $2(x+y)+e=1$. The bound in the field `step` of the `Link`, applied with the derivative from `plain`, says that the number of unmatched endings of $a$ at $y$ is at most the multiplicity of $(b,e)$ for $\sigma$, which is zero. The second assertion of `HNTRunsStatement` then gives `Run 2 l (a + doubled c (n/2)) c`. For $\tau$, when $l>0$ the multiplicity of $(b,n)$ is exactly two, since $\sigma$ has no block of length $n>n-2l$, and no length lies strictly between $n-2l$ and $n$. The second conclusion of `strings` with $k=2$, $d=n$ and coordinate $c$ gives the chain.

## Specialization to the setting

For a highly non-tempered summand $\pi$ apply the two assertions with $\sigma=\sigma_0$, $\tau$ the dual of $\pi$, and $a$, $c$ from `Data`; `Setting.param` and `Setting.param₀` give the parameter relation, and the fields `old` and `added` of `Data` give the two relations. The `Link` of `Data` allows comparison at every length, so it restricts to each of the two ranges.

For `Setting.Inputs.upper`, an old block of length at least $n$ exists, so `upperNeighbor_spec` shows that $(b,d_+)$ occurs in $\varphi_0$ and that $d_+$ is minimal among such lengths at least $n$. By `Setting.parity`, $d_+-n$ is even, so $d_+=n+2l$ with $l=(d_+-n)/2$, and minimality excludes lengths strictly between $n$ and $d_+$.

For `Setting.Inputs.lower`, no old block over $b$ has length at least $n$; put $l=(n-d_-)/2\le\lfloor n/2\rfloor$. An old block of length $d>n-2l$ would have $d<n$, so the lower neighbor exists and `lowerNeighbor_spec` gives $d\le d_-$, which contradicts $d>n-2l\ge d_-$. When there is no old block over $b$ at all, there is nothing to exclude. The field `branch` of `Setting.Inputs` is the branching hypothesis of the statement.
