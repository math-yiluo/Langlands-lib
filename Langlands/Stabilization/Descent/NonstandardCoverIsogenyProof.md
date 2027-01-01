# Proof of the rational comparison for the covers

[`NonstandardCoverIsogenyStatement`](NonstandardCoverIsogeny.md) concerns the
induced map $j_{*,\mathrm{sc}}$ of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.9.3, p. 925, used again for the global
Levi pair in VII.9.5, p. 929. The theorem `nonstandardCoverIsogeny` constructs
the rational isogeny and proves uniqueness from the cocharacter square alone.
The full triple on the covers is the subject of
[`NonstandardCoverTripleStatement`](NonstandardCoverTriple.md).

## Comparing the ranges

Write $X_* , Y_*$ for the rational cocharacter maps of the covers
$X\colon A\to M$ and $Y\colon B\to N$. The integral maps are injective by
`DiagramDerivedCover.injective`, and flatness of $\mathbb Q$ over $\mathbb Z$
preserves injectivity. Let $f=L.j_*\circ X_*$ and $g=Y_*$. For a root $i$ of
$B$ write $k_i=X_I^{-1}\tau_L Y_I i$ for `CoverIsogeny.index L X Y i` and
$b_i=b_L(Y_I i)>0$. The coroot formulas for the covers and $L$ give
$$
f(k_i^\vee)=b_i g(i^\vee).
$$
The coroots span the rational cocharacter space of each cover by
`DiagramDerivedCover.semisimple`. Since $i\mapsto k_i$ is bijective, the
formula puts the range of $f$ in that of $g$. Multiplication by $b_i^{-1}$
gives the reverse inclusion. Identifying each domain with this common range
gives a linear equivalence $p$ with $gp=f$. Cancelling $g$ now gives
$p(k_i^\vee)=b_i i^\vee$.

## The transpose and the root factors

Use `DiagramIsogeny.pairingEquiv` to identify rational characters with the
duals of rational cocharacters and take the transpose $p^*$. Each cover
preserves Cartan pairings by its root and coroot identities. Thus evaluating
the transpose identity for $L.j$ on $Y_I i$ and $(\tau_L Y_I j)^\vee$ gives
$$
b_i\langle k_i,k_j^\vee\rangle_A=b_j\langle i,j^\vee\rangle_B.
$$
By the formula for $p$, the right side equals
$\langle p^*(i),k_j^\vee\rangle_A$. Since the $k_j^\vee$ span, nondegeneracy
gives $p^*(i)=b_i k_i$. In `CoverIsogeny.lift`, the two scaling identities
give the four line comparisons by `TripleLeviProof.carriesLines_of_scale`.
For the simple subsets, `CoverIsogeny.simple` uses `Based X`, `Based Y` and
`L.simple` to identify simple indices under $i\mapsto k_i$.

Finally, `CoverIsogeny.unique` cancels $g$ in the commuting square for any
two solutions. Their cocharacter maps agree, so their character maps agree
by the transpose identity and nondegeneracy. This determines the isogeny.
