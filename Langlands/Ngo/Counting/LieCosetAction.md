# Picard and coefficient actions on integral Lie cosets

`Langlands.Ngo.Counting.LieCosetActionStatement` concerns a valued extension $L/F$, a coefficient automorphism $ρ$ over $F$ preserving and reflecting the integer ring, and a group model $M$ with relative Lie vector schemes for the model and the generic fibre. The automorphism preserves and reflects the Lie test $D$ defined by `lieIntegralTest`.

Fix a rational Lie point with extension $y$ to $L$, and identify a commutative group $J$ with its scheme stabilizer. Let $N$ be an integral model of $J$, let $c$ denote the resulting identification of $J(L)$ with the stabilizer of $y$, and let $U$ be the integral subgroup of $G(L)$ for $M$. Consider the cosets $gU$ with $g^{-1}y$ passing the test $D$. Assume that $g^{-1}c(j)g$ belongs to $U$ for each such representative $g$ and every point $j$ integral for $N$ over $\mathcal O_L$.

Then `PicardPoints N L` acts on these cosets and there is a permutation $τ$ of the locus. The class of $j$ acts by left multiplication by $c(j)$, and $τ$ carries $gU$ to $ρ(g)U$. This permutation intertwines the action through `picardAut N L ρ hρ`.

This internal construction gives the coset version of the local affine Springer action used in the mass comparison. The conjugation hypothesis expresses the integrality needed to descend the stabilizer action. Its geometric verification and comparison with a moduli functor are separate problems.
