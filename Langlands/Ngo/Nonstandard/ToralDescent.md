# Descent of the paired Cartan and characteristic isomorphisms

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §§1.12.5–6, pp. 24–25, twists the split comparison by the common outer torsor. Chapter 4, p. 56, and §4.18, p. 89, further twist by a line bundle. Compare Halleck-Dubé, [*The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Definitions 17.3–4 and Proposition 17.5, pp. 172–173. The statements here concern the two toral schemes, the quotient map and the regular open. The Weyl group scheme and the identification with Lie algebras of maximal tori are separate comparisons.

## Data in a common frame

Work over a scheme $S$ over a commutative ring $R$. Fix paired based root data $A,B$ with rational pullback $\psi^*$, actions $a,b$ of a group $D$ and a right étale $D$-torsor $\rho$ on $S$. Let $M,N$ be [toral twists](../ToralTwist.md) along this torsor for $a,b$ respectively. In the application the actions are the two projections of the common outer action. The formulation allows any such presentation, with no finiteness restriction on $D$.

`IsPairedTwistIso ψ M N g h` prescribes the two isomorphisms $g$ on Cartan spaces and $h$ on characteristic spaces in all frames of $\rho$. A single pair of algebra isomorphisms over $R$ has to induce both maps after pullback to $S$ and twisting. On linear generators the first algebra map realizes $\psi^*$ wherever both characters are integral, and the second is its restriction to invariants. These conditions refer to the [split comparison](ToralSchemes.md). They make no assertion about an isomorphism of integral character lattices.

## Statements

`ToralDescentStatement` assumes both lattice indices are units in $R$ and the actions satisfy `ψ.ActsTogether` element by element. It asserts existence and uniqueness of the pair prescribed in all frames, and the identity
$$
 N.\mathrm{cover}\circ g=h\circ M.\mathrm{cover}.
$$
It also asserts $h^{-1}(N^{\rm reg})=M^{\rm reg}$ on the characteristic spaces when $2$ is a unit or both root systems are empty. The second alternative covers the empty discriminant products even in characteristic two. The hypotheses on units are available over algebras of a field satisfying [the paired residue conditions](PairedCharacteristic.md).

For the descent argument, the two split maps commute with the group actions by equivariance for compatible automorphisms. Descend the maps and their inverses separately. Uniqueness in the split comparison and uniqueness of a morphism with fixed expressions in frames give the claimed uniqueness. The quotient square and equality of opens can be tested on an étale cover with frames. There `ToralTwist.regular_chart` reduces the open to the split one.

`ToralTwistEquivarianceStatement` takes any isomorphisms with these frame expressions and any [descended scalar actions](../ToralTwistDilation.md) on the two twists. Assuming only that the second index is a unit, it asserts equivariance of both isomorphisms for the corresponding [dilations](../Hitchin/DilationOfGm.md). The scalar actions in frames are given by the split actions via the pullback adjunction. Thus [split equivariance](ToralNaturality.md) applies in each frame, and equality of morphisms is étale local. This supplies the equivariance needed to pass to a line bundle twist.
