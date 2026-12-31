# Proof of the regular coefficient at the Kostant value

`Langlands.Endoscopy.Tempered.kostantSlices` proves
[KostantSlicesStatement](KostantSlicesStatement.md).

The private lemma `conventions` expands the two cases of
[Outer.WhittakerFactors.weight](../Outer/PinnedPhaseStatement.md). Put
$z=\Delta_{II}(\Delta_I\Delta_{III})^{-1}$. Commutativity and inversion
in the complex units show that removing epsilon leaves $z$ in the prime
case and $z^{-1}$ otherwise. In both cases the original weight is epsilon
times this result. In particular, the change of convention inverts the
factor remaining after removal of $\epsilon$ and leaves $\epsilon$ itself
unchanged.

For a representative with transporter $b_j$, `factor_smul` evaluates the
orbit factor via the transporter. `LieSplitting.value` expresses it as the
root scalar times the character evaluated on the cocycle class at $b_j$.
The assumed character identity identifies this value with $z$.

By equivariance, if $g$ takes the distinguished representative to a point
mapping to $Y$, its image before translation is $\rho(g^{-1})Y$. The
Galois invariance of $\rho(g^{-1})$ and the root product formula allow
[kostantSplitting](KostantSplittingProof.md) to give $L_{R(r_0)}=1$.
Here each root argument $d_h$ equals the chosen unit $a_h$, so every
active root character in the product is evaluated at one. Inversion fixes
one, hence $w_{R(r_0)}=1$ in both conventions.

`OrbitRow.withWeights` retains the representatives and replaces the row
weights. Apply the simultaneous slice hypothesis with the multiplier
$j\mapsto w_j$, then with $j\mapsto\epsilon w_j$. The reference weights
$u_j$ thus become $u_jw_j$ and $u_j\Delta.\mathrm{weight}(t_j,\delta_j)$,
respectively. The resulting coefficients are $\Lambda(r)=w_{R(r)}$ and
$\epsilon\Lambda(r)$. In particular $\Lambda(r_0)=1$ and the full transfer
weight at $R(r_0)$ equals $\epsilon$. This calculation leaves the value
of $\epsilon$ unspecified.
