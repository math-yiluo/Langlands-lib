# Stable regular descent on elliptic tests

Arthur, *On the transfer of distributions. Weighted orbital
integrals*, §7, p. 62, defines the stable coefficient in (7.1) and
gives the stable descent formula in Theorem 7.1(b), (7.3). We use
the form for a single field and regular stable rows to isolate the
nonelliptic contribution to testing on cuspidal functions.

Fix a source Levi $M$ of $X$ over a nonarchimedean local field of
characteristic zero, a triplet with stable inputs $S$, a system $B$,
a stable class parameter on $M$ and descent laws.
`StableCuspidalDescentStatement` first asserts equality of the stable
orbital rows at any two regular points of $M$ with the same parameter.

Suppose given a Levi cover of $M$. For each member $R$ and each
$M$-regular point of $R$ whose image is $X$-regular, assume data
`StableRegularDescent`. These data give a finite formula for the
weighted stable row on $M$. Each summand is the pullback, by a
normalized constant term to some $Y$, of a weighted stable row on
$R$ for $Y$, with its own triplet, stable inputs and system. All
summands use the same point of $R$ and the two embeddings into $X$
agree. The coefficient is `descentE` for the supplied real subspaces
and subgroups. It is zero off the direct sum condition and otherwise
is the ordinary measure factor divided by the relative index of
$Z_X$ in $Z_M \cap Z_Y$.

The data include $\mathfrak a_X \leq \mathfrak a_M <
\mathfrak a_R$ and $\mathfrak a_X \leq \mathfrak a_Y \leq
\mathfrak a_R$. Whenever $\mathfrak a_Y \ne \mathfrak a_X$ the
upper Levi must be proper. The formula and these data are hypotheses.
In particular, their realization by the actual split components,
fixed dual centres and compatible systems is a separate input.

The conclusion is that the weighted integral of every $X$-regular
row nonelliptic in $M$ vanishes on `X.elliptic`, the tests vanishing
at all nonelliptic regular points of $X$.
