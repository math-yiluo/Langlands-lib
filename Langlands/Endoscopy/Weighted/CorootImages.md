# Coroot images for a paired Levi inclusion

[Halleck–Dubé, Notation 17.8 and Theorem 17.9, pp. 173–174](https://arxiv.org/pdf/2611.26750v1#page=173)
uses indices on integral **fixed** coroot lattices. The calculation with dual centers in
[Lemmas 17.13 and 17.18, pp. 175–176 and 180–181](https://arxiv.org/pdf/2611.26750v1#page=175)
involves **coinvariants**. `CorootImagesStatement` expresses the needed passage for
one pair of inclusions $M_i\subset H_i$, allowing $H_i$ to be intermediate Levis.
It extends the [simple orbit calculation](../Nonstandard/CorootOrbit.md) by keeping
track of the integral kernels and working with a basis adapted to this inclusion.

Write $Y_i$ for the cocharacter lattice, $C_i(H)$ for the integral span of the
coroots of $H_i$, and

$$
 S_i(H)=\langle y-\gamma y:\gamma\in\Gamma,\ y\in Y_i\rangle+C_i(H).
$$

These `centerRelations` are the equations cutting out the fixed dual center in the
complex dual torus. A character of $Y_i$ is trivial on all differences exactly when
it is Galois invariant, and trivial on the coroots exactly when it lies in the dual
Levi center. `centerRelations_mono` follows by monotonicity of integral span.

Both projections use the rational quotient `LeviPair.relations` on the second side,
which kills the action differences and the rational span of $C_2(M)$.
`firstProjection` uses $\psi_*$ before projecting, and `secondProjection` uses the
natural projection. Put $R_i(H)=q_i(S_i(H))$.

`PairedCoroots M H` specifies permutation bases for $C_i(H)$, indexed by the same
finite Galois set, whose common stable subfamily generates $C_i(M)$. The first basis
maps under $\psi_*$ to the second with positive rational factors constant along
orbits. These are hypotheses on the integral lattices. This module does not assert
existence of such bases. The indexing set and bases can vary with $H$.

Under these hypotheses the statement asks for

$$
 \ker(q_i)\cap S_i(H)=S_i(M),\qquad
 [R_2(H):R_1(H)]=
 \frac{[C_2(H)^\Gamma:\psi_*C_1(H)^\Gamma]}
      {[C_2(M)^\Gamma:\psi_*C_1(M)^\Gamma]},
$$

including commensurability of the projected images. The kernel equality controls
integral relations even if the full coinvariant lattice has torsion. Orbit sums on
the fixed side and one representative per orbit on the coinvariant side account
for the same factors outside the distinguished subfamily. `pairedScalar_full`
identifies the displayed quotient with `CommonAction.coefficient` when both
ambient root subsets are full, by unfolding the [index definition](../Nonstandard/LatticeCoefficient.md).
