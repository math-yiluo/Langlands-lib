# Restriction and the index of nested annihilators

`Langlands.Endoscopy.Nonstandard.annihilatorQuotient` proves
[`AnnihilatorQuotientStatement`](AnnihilatorIndex.md), the character calculation
behind the reversal of indices in Waldspurger §6.3 after (20).

Let $A\le B\le X$ with $X$ a finite free abelian group and $[B:A]$ finite.
Write $K(S)$ for the characters $X\to\mathbb C^\times$ trivial on $S$.
Then $K(B)\le K(A)$, since triviality on $B$ implies triviality on $A$.
Restriction gives the isomorphism

$$
 K(A)/K(B)\;\xrightarrow{\ \sim\ }\;\operatorname{Hom}(B/A,\mathbb C^\times),
 \qquad [t]\longmapsto\bigl([b]\longmapsto t(b)\bigr).
$$

## The map on representatives

`restrictToQuotient` first restricts $t\in K(A)$ to $B$. This character kills
`A.addSubgroupOf B`, the copy of $A$ inside $B$, so `QuotientAddGroup.lift`
gives a character of $Q=B/A$. Lean uses additive notation for the complex units
during this lift and then returns to `TorusPoints Q`. Every element of $Q$ has a
representative in $B$, so equality of characters can be checked on these
representatives. This proves compatibility with pointwise multiplication and
shows that the kernel consists exactly of those $t$ trivial on $B$.

For surjectivity, pull a character $\chi$ of $Q$ back along $B\to Q$.
By [extension of complex characters](../../Topology/ComplexCharacterExtension.md),
the divisibility of $\mathbb C^\times$ gives an extension $t$ along $B\hookrightarrow X$.
Every $a\in A$ belongs to $B$ and maps to zero in $Q$, so $t(a)=\chi(0)=1$.
Thus $t\in K(A)$, and its image is $\chi$ by evaluation on $B$.
The [first isomorphism theorem](../../Group/CharacterAnnihilatorTransport.md)
`quotientMulEquivOfKer` now gives the displayed map. Its value on $[t]$ at $[b]$
is $t(b)$ by definition, independently of the choice of extension.

## The two cardinalities

The first equality below follows by taking cardinalities of the isomorphism.
The second uses `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` on
`Multiplicative Q`. The finite-index hypothesis makes $Q$ finite, and $\mathbb C$
contains a primitive root of unity of order equal to the exponent of $Q$.

$$
 [K(A):K(B)] = \#\operatorname{Hom}(Q,\mathbb C^\times) = [B:A].
$$

In Lean the two outer terms are `(latticeAnnihilator B).relIndex (latticeAnnihilator A)`
and `A.relIndex B`. The latter is nonzero by hypothesis, so the former is also
nonzero. This proves finite relative index even when the annihilators themselves
are infinite.
