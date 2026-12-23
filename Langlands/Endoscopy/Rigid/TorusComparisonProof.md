# Comparison for a torus

`Langlands.Endoscopy.Rigid.torusComparison` proves `TorusComparisonStatement`. The source is Tasho Kaletha, *Rigid inner forms vs isocrystals*, [arXiv:1502.00650v2](https://arxiv.org/abs/1502.00650v2), §3.3, pp. 8–9, especially (3.13), (3.14), Lemma 3.1 and Proposition 3.2. The statement takes the pushout map and the two families with their specified properties as hypotheses.

Write $E=K^N$, $n=[E:F]$, and $D(y)=ny-N_{E/F}y$. For the given object $X=[Z\to S]$ with quotient $q:S\to\bar S$, the input representative $\bar y$ satisfies $n\bar y=q_*D(y)$. This expresses the image of $y-N^\diamond(y)$ with the denominator cleared. The theorem identifies the image of $\iota_X([\bar y])$ in $H^1(u\to W,S\to S)$ with the pullback of $\kappa_S(y)$.

## Proof

The proof implements the induced-torus reduction of Proposition 3.2 one cocharacter at a time. By `regularTorusLift` there is a torus $T$ with a regular basis $b$ indexed by $\Gamma/N$ and an $F$-morphism $p:T\to S$ carrying $b_1$ to $y$. This suffices because the input on the Kottwitz side is already given by a cocharacter.

Use the object $A=[T[n]\to T]$ with quotient $[n]$. The representative $v=D(b_1)$ defines a torsion class by `normDifference_torsion`. The lemma `comparison_regular` proves the comparison for $A$ and $b_1$. Its proof uses the lifting condition of `IsKalethaTorusFamily` for the individual representative $v$ at this level. The norm of $v$ vanishes and $nv$ comes from the lattice under $[n]$. On the Kottwitz side the inverse in the pushout character accounts for the minus sign in the formula.

By `TorusObject.IsValid.common_multiple`, there is a positive integer $a$ such that both $X$ and $A$ map to $B=[S[an]\to S]$. The maps of underlying tori are the identity and $p$, and the quotient maps are $r:\bar S\to S$ with $rq=[an]$ and $[a]p$, respectively. Functoriality gives
$$
n r_*\bar y=[an]_*D(y)=n([a]p)_*v.
$$
The cocharacter lattice of $S$ is torsion free, so these representatives agree after cancelling $n$. They define the same torsion class for $B$.

Apply naturality of $\iota$ to both maps into $B$ and then enlarge the subgroup to all of $S$. The lemma `toFull_map` checks on cocycles that enlargement commutes with the map induced by a morphism of tori. Thus the image from $X$ is the pushforward along $p$ of the image from $A$. Finally `mapFull_comparison` uses naturality of $\kappa$ and the pointwise compatibility of postcomposition by $p$ with pullback along $W\to\mathcal E$. This identifies the pushforward with the required pullback of $\kappa_S(y)$.
