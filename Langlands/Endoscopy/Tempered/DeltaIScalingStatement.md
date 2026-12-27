# Comparing the values of the first factor after rescaling

`DeltaIScalingStatement` gives the first comparison in AGIKMS, Appendix D.3,
proof of Lemma D.3.1, pp. 186–187, at the level of $\Delta_I$. It carries
the change of splitting through the definition of the factor, including
the passage to the preimage torus and the Tate–Nakayama pairing.

Let $F$ be a nonarchimedean local field with separable closure $K$ of
characteristic zero. Fix an affine group scheme $G$ over $F$ and a choice
`a` of the cover and maximal torus $T$ as in `AlgebraicFundamentalGroup.Choice`,
with affine cover locally of finite type. Let $d$ and $q$ be rational
splittings of the cover differing only by multiplying the simple vectors
of $d$ by the corresponding entries of a Weyl-invariant family $b$ of units
on its roots. Take a unit-valued function $B$ on the characters of the
preimage torus $T_{\mathrm{sc},K}$ which agrees with $b$ on roots transported
by every conjugating isomorphism from the pinned torus over $K$.

Suppose $A,A'$ are $a$-data on $T$ with
$A'_\alpha=A_\alpha B(\pi^*\alpha)$ on roots, where
$\pi:T_{\mathrm{sc}}\to T$ is the given torus map. For any $s_T$, the
predicates `IsDeltaIValue` for $(q,A)$ and $(d,A')$ are equivalent at
every unit $v$. Consequently the total functions `deltaI` give the same
result, including when neither predicate has a witness. The comparison
does not require existence or uniqueness of a value.
