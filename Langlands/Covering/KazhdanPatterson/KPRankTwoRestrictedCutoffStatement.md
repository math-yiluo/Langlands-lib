# Restricted tests in the rank-two cutoff comparison

This is an internal analytic input to `KPRankTwoLabelledCutoffStatement`. It specifies an ordinary restricted integral, a projection and a normalization on infinite factors. The comparison of truncated traces itself is a hypothesis here.

## Test data

Use the rank-two cover of twist zero over a number field with compact additive adelic quotient and a primitive root of the covering degree. Let $c$ be any positive volume ratio satisfying `KPOrdinaryHaarScale`. Use a finite nonzero right-invariant covering quotient measure, a genuine discrete summand with prescribed continuous automorphic central character and a Lie group model of the pure archimedean subgroup.

As in `KPRankTwoLabelledCutoffStatement`, for every sufficiently large finite set $V$ with tame complement fixing the summand, take arbitrary outside Haar measures and an orthogonal irreducible decomposition of the covering discrete spectrum containing that summand. Choose central labels, then restrict to the prescribed character. Use compatible splitting topologies at $V$, arbitrary Haar measures, and the norm and continuity hypotheses of that statement. Assume trace class of the extended covering operators $Z(a,s,k)$ for all real labels $a$, manifold tests $s$ at infinity and anti-genuine tuples $k$ at $V$. These operators use the finite tests, the square $A_s^*A_s$, and the outside fixed-space projection on the given label.

Choose continuous ring identifications between the two finite completion models with continuous inverses. For any positive projected Haar ratios $r_v$, choose an orthogonal irreducible decomposition $A$ of the ordinary discrete spectrum with real labels $d_0$ and a smooth compact ordinary kernel $g(a,s)$ at infinity. For $f$ an ordinary tuple at $V$, form
$$
 T(a,s,f)=\frac{\operatorname{kpOrbitalWordScale}(V,n,r,1)}{c}
 \operatorname{kpLinearRestrictedAction}(V,g(a,s),f')M_a .
$$
Here $f'$ transports $f$ via the chosen identifications and $M_a$ projects onto the closed sum of members of $A$ with label $a$. The volume ratio compensates for passing from product measures to adelic Haar measure.

## Comparison and infinite traces

For every $a,s,k$ and every componentwise orbital match $f$, require heights $y_i\to +\infty$ and measurable cutoffs on both quotients with omitted measures tending to zero. The covering cutoff trace uses `tameScale` times the trace with the covering word applied after $Z(a,s,k)$. The ordinary cutoff trace uses `ordinaryCutoffTrace` with the ordinary word applied after $T(a,s,f)$. After adding respective corrections $M,N$, the difference must be $y_i c_l+o(1)$ for each outside word $l$, with the same cutoffs and heights for all words.

`KPLineExpansion` requires each correction to be a linear term in $y_i$ plus a Fourier sum at zero, a Fourier sum at frequencies escaping compact sets on each line, and a remainder tending to zero, word by word. The two sums may use distinct families of unitary lines, each with integrable densities whose integral norms are summable. This condition comes from the Fourier decay argument in `KPRankTwoLineFourier`.

For $P\in A$ spherical outside $V$ with a positive real part of its weight in some matched $T(a,s,f)$, require `KPOrdinaryArchTrace` at $g(d_0(P),\cdot)$. For every isometrically occurring irreducible unitary infinite factor with a nonzero trace on at least one such kernel, the traces on all of them must be a single scalar of modulus one times one `KPManifoldTraceFactor` for the covering manifold tests. This condition concerns actual infinite factors of ordinary summands, including residual ones when they contribute.
