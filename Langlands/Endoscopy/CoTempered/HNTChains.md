# Classical derivative strings for highly non-tempered summands

`HNTChainsStatement` gives a conditional passage from the GL calculations of `HNTRunsStatement` to the two derivative assertions in `Setting.Inputs` for Lemma 7.1.3, pp. 120–122 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3. It uses the full derivative criterion in `DerivativeSystem.Criterion`. The two choices of tempered tail in the odd empty case are a separate hypothesis.

## Comparison for one exponent

Put $n=2\alpha+1$ and take the GL coordinate $c$ such that $x+c=-\alpha$. In `Link`, $a$ describes negative Langlands data on the line of $\rho$, and $\sigma$ is a tempered class with distinguished Weil label $b$. In the intended application the Aubert dual of $\sigma$ embeds into induction from the GL head of $a$ together with data on other lines and a tempered tail. The relation between $a$ and $\sigma$ is a parameter. Only its following compatibility is required.

At an allowed $d\ge2$ with $x+y=-(d-1)/2$, suppose the highest GL derivative at $y$ has order $k$ and gives the head of $a'$. Then $k$ is at most the multiplicity of $(b,d)$ in the parameter of $\sigma$. At positive multiplicity the full classical derivative at $(d-1)/2$ is nonzero exactly when $k$ reaches that multiplicity. On success the resulting tempered class is related to $a'$. Establishing these hypotheses for actual representations requires the comparison of Jacquet modules with the negative GL data and the exchange under Aubert duality. The statement does not prove that comparison.

## Consequences

Suppose $\tau$ has the parameter of $\sigma$ with two copies of $(b,n)$ added. Relate $\sigma$ to $a$ and $\tau$ to $a+D(c,\lfloor n/2\rfloor)$ using the doubled points of `MixedPoints`.

* If $(b,n+2l)$ occurs for $\sigma$ with no intermediate lengths above $n$, a successful chain of length $l$ starting there for $\sigma$ also succeeds for $\tau$. The full multiplicity moves down unchanged through the gap. On the GL side these coordinates precede $c$.
* For $l\le\lfloor n/2\rfloor$, suppose there are no old blocks over $b$ above $n-2l$. Then the chain of length $l$ from $n$ succeeds for $\tau$. The bound for the old GL head excludes unmatched endings below $c+l$. Each pair of added points therefore supplies a full derivative of order two. This includes the last derivative at $d=2$ when $n$ is even and $l=n/2$.

The first two implications restrict the comparison to the indicated lengths. With `Data` providing a comparison at all lengths for the base and every highly non-tempered summand, the upper and lower neighbors give these gaps. The odd case without a block uses $\lfloor n/2\rfloor$ steps, as does the formal lower neighbor zero for even $n$. Together with the branch hypothesis this supplies `Setting.Inputs`.
