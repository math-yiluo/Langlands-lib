# The Weyl group isomorphism determined by rational characters

`Langlands.Ngo.Nonstandard.weylComparison` proves `WeylComparisonStatement` in [WeylComparison](WeylComparison.md). This is the isomorphism of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12.4, p. 24, with compatibility as used in the proof of Lemma 1.12.6 (`ngo-2010-fundamental-lemma-published`, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`). Uniqueness here refers to the action on rational characters.

For each datum $D$, `rationalAction` is the homomorphism $\rho_D$ from the Weyl group to the linear automorphisms of $X_{D,\mathbf Q}$ obtained by extending the weight action from $\mathbf Z$. It is faithful. If two actions agree on this space, evaluate at $1\otimes x$ for each lattice vector $x$. The map $x\mapsto1\otimes x$ is injective by `Module.Flat.tensorProduct_mk_injective` since the character lattice is free and hence flat. This gives equality of the integral weight automorphisms. Mathlib's `RootPairing.Equiv.weightHom_injective` then gives equality in the ambient automorphism group, hence in its Weyl subgroup.

Write $f=\psi^*\colon X_{B,\mathbf Q}\to X_{A,\mathbf Q}$. The relation `paired` on $W_A\times W_B$ is given by
$$
\rho_A(a) f=f\rho_B(b).
$$
It contains the identity pair and is closed under componentwise multiplication. Every generating reflection on either side belongs to such a pair. Indeed, `ψ.roots` gives a matching line on the other side, and [reflectionComparison](ReflectionComparisonProof.md) gives the displayed equality for those reflections. This uses both inclusions of the equality of sets of root lines and makes no choice of a positive scaling.

The lemma `extend_from_reflections` applies `RootPairing.weylGroup.induction` to the property of having a partner. In the product case multiply the two partners. The explicit identity case also covers an empty root system. Applying this argument first to the relation and then to its converse proves existence on both sides.

Injectivity of $f$ and faithfulness of $\rho_B$ give at most one $b$ for each $a$. Surjectivity of $f$ and faithfulness of $\rho_A$ give at most one $a$ for each $b$. Choose partners in both directions. These two functions are inverse by uniqueness, and the partner of $ac$ is the product of the partners of $a$ and $c$. This constructs $e\colon W_A\simeq W_B$ satisfying `IntertwinesWeyl ψ e`. Any other such isomorphism gives the same partner for each $a$, so agrees with $e$ by extensionality.
