# Local orthogonality for exact supports

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.6.2 (p. 126) and §7.7 (p. 129), uses vanishing of Hom between different support summands to isolate the diagonal blocks of the cap action. `SupportOrthogonalityStatement` gives a geometric criterion for this vanishing.

Let $X$ be of finite type over a finite field or its algebraic closure, with coefficients of residue characteristic invertible on $X$. Let $g:Y\to X$ preserve the middle perverse heart. For every simple perverse sheaf $T$ which has no subobject or quotient on the complement of an open $U$, `PreservesSimpleBoundary` asks for the same assertion for $g^*T$ and $g^{-1}U$. It tests whether an object is killed on the latter open by derived restriction. This avoids imposing a middle perversity on that open.

For open immersions the statement supplies both properties of $g$. For arbitrary $g$ satisfying them, if $K,L$ are finite sums of simple perverse sheaves of respective exact supports $Z,W$ with $Z\ne W$, then
$$
\operatorname{Hom}_{D^b_c(Y)}(g^*K,g^*L)=0.
$$
The supports need not be disjoint. Removing one of them leaves a nonzero restriction of each simple summand of the other in at least one of the two directions. The boundary condition for that direction suffices. Application to a strict local scheme requires the pullback hypotheses there.
