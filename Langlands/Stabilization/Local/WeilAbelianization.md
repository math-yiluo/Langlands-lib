# Idèle class coordinates on the splitting kernel

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.5, pp. 1235–1236, restrict a cocycle to the Weil group of a
splitting field $E$. They use the resulting character $\chi_\delta$ in
the finiteness argument following (1). `WeilAbelianization.Statement`
spells out the passage from such characters to idèle class characters
in the inverse limit model of the Weil group.

Fix a number field $F$, an extension $\Omega$ and a `WeilMapSystem` $S$
for the finite Galois intermediate fields of $\Omega/F$. Write $W$ for
its inverse limit. For any layer $E$, let $p_E:W\to W_{E/F}$ be the
level projection. The splitting kernel $H_E$ is the kernel of the
composite

$$
 W\xrightarrow{p_E}W_{E/F}\longrightarrow\operatorname{Gal}(E/F)
$$

called `WeilLocalization.projection S E`. By exactness, $p_E(H_E)$ lies
in the image of the idèle class inclusion $i_E:C_E\to W_{E/F}$.
`toSubgroup` restricts $p_E$ to these subgroups. `toClasses` follows
this restriction by the inverse of $i_E$ on its image, so
$i_E(\mathrm{toClasses}(x))=p_E(x)$ by `inclusion_toClasses`.

The statement says that $p_E$ and $\mathrm{toClasses}:H_E\to C_E$ are
continuous, open and surjective, and that

$$
 \ker(\mathrm{toClasses})=\overline{[H_E,H_E]}.
$$

In particular, for every commutative group $A$ with a Hausdorff topology,
each continuous homomorphism $H_E\to A$ factors through a unique continuous
homomorphism $C_E\to A$. This gives the character coordinates needed for
arithmetic finiteness. To identify unramifiedness in these coordinates one
also needs compatibility with the local Weil maps.
