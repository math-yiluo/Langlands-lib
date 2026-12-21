# Nonstandard endoscopic triples

Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §1.7, pp. 13–14, conditions (1)–(4) and the lemma between them, gives the lattice maps, the Weyl comparison and equivalence (`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256 `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`). The correction in §2 of the 3 November 2009 Errata concerns the twisted type 3 factor, absent here (`waldspurger-2009-errata-pondere-tordu`, SHA-256 `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`). Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I, III.6.1, pp. 375–376 and III.6.4, pp. 383–384, use compatible chambers and then corresponding standard Levis (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## Groups and lattices

Work over a characteristic-zero field $F$ with algebraic closure $K$. This algebraic part makes sense without a topology. The structures permit any splitting field carrying the indicated data. `Weighted.DiagramPinned` supplies the actual group over $F$, a maximal torus defined over $F$ and a pinning over $K$. `LocalDuality.pinningDatum` uses the character and cocharacter lattices of this torus over $K$. `RationalChamber` requires the ordinary action to equal the star action, so the chamber of the geometric Borel is Galois stable. The auxiliary simple root vectors need not descend.

`Triple A B` requires that both groups be quasi-split and algebraically simply connected, including semisimplicity by `GroupScheme.IsSimplyConnected`. Its parent `LeviTriple` retains all conditions except simple connectedness and semisimplicity. This permits the full reductive Levi groups and retains their central directions. No ordinary dual endoscopic datum or transfer factor enters the definition.

Use the [rational isogeny](PairedRootData.md) `j` itself. Its maps `push` and `pull` are the transpose pair $j_*:Y_{1,\mathbb Q}\to Y_{2,\mathbb Q}$ and $j^*:X_{2,\mathbb Q}\to X_{1,\mathbb Q}$. `ActsTogether` for each automorphism of $K/F$ imposes equivariance on both lattices after rationalization. With index $i$ on side 2 the signed formulas are
$$
j^*\alpha_{2,i}=b_i\alpha_{1,\tau i},\qquad
j_*\check\alpha_{1,\tau i}=b_i\check\alpha_{2,i},\qquad b_i>0.
$$
`roots` uses `Ngo.Nonstandard.ScalesRoot`. Pairing the first equality with $\check\alpha_{1,\tau i}$ gives twice the root scale and by transposition twice the coroot scale, explaining the common $b_i$ of the lemma (ii). The bijection $\tau$ preserves positive and simple roots in both directions. This uses the choice of the second Borel of (i), as in III.6.1. These signed identities imply the four line conditions already included in `j`, since nonzero rescaling preserves each span. An arbitrary line isogeny carries no such chamber choice.

## Induced maps and comparison

`LeviTriple.lieMap` acts on $\operatorname{Hom}_{\mathbb Z}(X_i,K)=\mathfrak t_i(K)$ by precomposing the extended functional with $j^*$. This is scalar extension of $j_*$ by transposition. It uses `Weighted.toralTransport` and the characteristic-zero unit result `DiagramCartanProof.toralUnits`. `LeviTriple.weyl` is the unique isomorphism intertwining the rational character actions given by `Ngo.Nonstandard.weylComparison`. `TripleComparisonStatement` asks that it take each reflection to the matched reflection and intertwine $j_*$ on cocharacters as in (iii). The inverse of Mathlib's contravariant `coweightEquiv` acts on the left.

The same statement asks for the reverse scale $c/b_i$ for $c j_*^{-1}$. In type $B_n,C_n$ the forward simple scales are $1,\ldots,1,2$ on p. 14. The reverse map there has scales $1,\ldots,1,1/2$ with $c=1$. III.6.1 (3) uses $c=2$, thus $2,\ldots,2,1$ in that order, sending the short coroot to the long one. The second group in (3) is read as $G_2$ by the reversal of (2).

`TorusPairIso` tests the induced integral map by composition on every geometric cocharacter with the actual group isomorphism over $F$. Since it is an isomorphism on the lattices of split tori, this identifies both tori. `ScaleSquare` is $\theta_{2,*}j_*=c j'_*\theta_{1,*}$. `Equivalent` uses $c\ne0$ and `MWEquivalent` uses $c>0$. The final comparison separates the positive square from the square with scalar $-c$ for $c>0$. This describes exactly the change in the allowed witnesses without asserting that the two cases are disjoint or that a chosen isomorphism preserves the Borels. This file states the comparisons.
