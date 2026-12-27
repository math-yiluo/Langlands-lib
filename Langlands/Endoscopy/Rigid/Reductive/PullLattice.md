# The rigid lattice on tori and pullbacks of z-extensions

These lemmas give a reduction on the lattice side of Kaletha, *Rigid inner
forms of real and p-adic groups*, Ann. of Math. **184** (2016), Theorem 4.11.
They use the presentation from §4.1 in terms of algebraic fundamental
groups. The reduction through z-extensions is an auxiliary argument.

For a valid torus object, `TorusObject.IsValid.latticeEquiv` identifies its
torsion quotient with the reductive lattice of the same object.
Apply [TorusLattice](TorusLattice.md) to the two identity maps. On
representatives this is `torusToFundamental`, as `latticeEquiv_val` records.

Let $X$ have quotient $G\to\bar G$ by the specified finite centre, assumed
to be an fppf quotient, and let $H\to\bar G$ be a z-extension with induced
kernel $Z'$. Over an algebraically closed separable closure, the pullback
$P=G\times_{\bar G}H$ defines a valid object with quotient $P\to H$.
`ReductiveObject.pullMap` projects its torsion lattice to that of $X$ by
[the map on the two augmentation quotients](../ReductiveLattice.md).
`pullMap_val` computes it on representatives by $\pi_1(H)\to\pi_1(\bar G)$.

## Injectivity

The projection $P\to G$ is also a central quotient by $Z'$, by base change.
Exactness on fundamental groups implies surjectivity of $\pi_1(P)\to\pi_1(G)$.
Consequently every augmentation relation downstairs lifts to one upstairs.
If the class of $x\in\pi_1(H)$ maps to zero, subtract a lifted augmentation
relation to arrange that $x$ itself maps to zero. This preserves membership
in the norm kernel at some level by `ReductiveLattice.isNormZero_iff`.

Exactness writes the corrected representative as the image of some
$z\in\pi_1(Z')$. The kernel inclusion is equivariant and injective, so $z$
has zero norm. The Galois group permutes an integral basis of $\pi_1(Z')$.
Thus `mem_coinvariants_ker` in [NormLattice](NormLattice.md) puts $z$ in
the span of augmentation differences. The map $Z'\to H$ lifts to $P$ by
pairing its inclusion with the trivial map into $G$. Hence the differences
map into $I\pi_1(P)$ (`kernel_augmentation`). This proves `pullMap_injective`.

## Joint surjectivity

For a class downstairs, choose a representative. It has norm zero at some
level. By [RegularNorm](RegularNorm.md) there is a z-extension and a lift of
that representative with zero norm. Its class on the pullback projects to
the original class. In `exists_pullMap` the extension may depend on the class.
