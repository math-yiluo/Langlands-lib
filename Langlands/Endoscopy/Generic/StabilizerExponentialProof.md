# Proof of the stabilizer chart restriction

The theorem `stabilizerExponential` proves `StabilizerExponentialStatement` from the module `Langlands.Endoscopy.Generic.StabilizerExponential` at all universe levels. It shrinks the given exponential chart $e$ to an open neighborhood of zero. On that neighborhood, $e(z)$ fixes $x$ exactly when $i(z)$ commutes with $X=i(x)$. Then it restricts the shrunken chart to the kernel of $d$ and the stabilizer of $x$.

## Exponentials commuting with a nilpotent element

The private lemma `commutes_exp_near_zero` says the following. For a nilpotent $X$ in the algebra $A$, every $y$ close enough to zero satisfies: $X$ commutes with $\exp(y)$ if and only if $X$ commutes with $y$.

Since $X$ is nilpotent, $1+X$ is a unit, and conjugation by it is an $F$-algebra automorphism $E$ of $A$. An element $w$ satisfies $E(w)=w$ exactly when $(1+X)w=w(1+X)$, that is, when $Xw=wX$. By `map_exp_sub_one` from `Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart`, $E(\exp y - 1)=\exp(E y)-1$, so $E$ fixes $\exp y$ exactly when $\exp(Ey)=\exp y$.

The theorem `exponentialChart`, applied with the whole of $A$ as the prescribed neighborhood, gives an open partial homeomorphism $u$ with $u(y)=\exp(y)-1$ and $0$ in its source. The lemma's neighborhood is the set of $y$ in the source of $u$ with $Ey$ also in it. This set is open and contains zero because $E$ is continuous, being linear on a finite-dimensional space, and $E0=0$. For such $y$, if $\exp(Ey)=\exp y$, injectivity of $u$ on its source gives $Ey=y$. The converse is immediate.

## The stabilizer condition and the kernel

Write $X=i(x)$. For $g\in G$, injectivity of $i$ and the formula $i(g\cdot x)=ρ(g)Xρ(g)^{-1}$ show that $g$ stabilizes $x$ exactly when $Xρ(g)=ρ(g)X$; the reverse implication multiplies on the right by $ρ(g^{-1})$. Injectivity of $i$ and the formula $i(dz)=Xi(z)-i(z)X$ show that $z\in\ker d$ exactly when $X$ commutes with $i(z)$.

Since $i$ is continuous with $i(0)=0$, the neighborhood of the previous section pulls back to an open set $W\ni 0$ in $Y$. Let $e'$ be the restriction of $e$ to the open set $W$, so its source is $V=e.\mathrm{source}\cap W$. For $z\in V$ we have $ρ(e(z))=\exp(i(z))$, so $e(z)$ stabilizes $x$ iff $X$ commutes with $\exp(i(z))$, iff $X$ commutes with $i(z)$, iff $z\in\ker d$. This proves the equivalence required on $V$, which is open, contains zero and lies in the source of $e$.

## Restricting a chart to subspaces

The private lemma `onSubspaces` handles a chart $e'$ from $Y$ to $G$ and subsets $C\subseteq Y$ and $H\subseteq G$ whose membership corresponds on the source of $e'$. It produces an open partial homeomorphism from $C$ to $H$ that has source the preimage of the source of $e'$ and agrees with $e'$ there. Both directions are composed with `Function.invFun` of the subtype inclusions. The correspondence of memberships makes these inverses act as true inverses on the relevant values: on the source in one direction, on the target in the other. The inverse laws follow from those of $e'$. Continuity comes from that of $e'$ and its inverse through the embedding property of the subtype inclusions. The module `Langlands.Endoscopy.Tempered.IsometryExponentialProof` uses the same construction for linear embeddings.

Applied to $C=\ker d$ and $H$ the stabilizer of $x$, this gives the chart $f$ with source the preimage of $V$ that agrees with $e$. Then $f(0)=1$ because $e(0)=1$.
