# Constructing the fixed split torus

The theorem `splitCenterStatement` proves the [split-center assertions](SplitCenter.md)
for the definition in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.1.1, p. 3. The argument below uses split
tori and lattices over the ground field.

Choose an [ordinary split component](../../GroupScheme/Rational/SplitComponentProof.md)
$j:A\hookrightarrow G$ of the connected reductive group. By the
[factorization of central maps](../../GroupScheme/Rational/SplitTorusFactorization.md),
$\theta j$ factors as $jd$. For every $a:S\to A$ the composite $ja$
is fixed if and only if $da=a$, by cancellation against $j$.

On the finite free lattice $X_*(A)$ take the kernel of $d_*-1$. It has
a retraction because the image is again finite free. The
[split subtorus construction](../../GroupScheme/Torus/SplitSubtorusRetract.md)
realizes the kernel by a torus $C$ with a split inclusion $u:C\to A$.
The equality $du=u$ can be checked on cocharacters of $C$. The composite
$ju$ is central and fixed. It is a monomorphism, hence a closed embedding
by the [split torus monomorphism theorem](../../GroupScheme/Torus/RelativeMonomorphismClosedImmersion.md).
For a fixed central map from any split torus $S$, first factor through
$A$. Every cocharacter of $S$ then lands in the kernel. Composing the
factor with the retraction to $C$ gives the required lift.

The factorization property applied in both directions gives a unique
isomorphism over $G$ between two choices. For the identity twist this
same argument inverts any inclusion into a larger central split torus,
which proves maximality. Finite generation of the cocharacter lattice
gives finite dimension after extension to the reals.

For any such $C$ and ordinary component $A$ of an affine group, the
embedding of $C$ factors through $A$. The resulting map on cocharacters
is injective by cancellation. Its image consists exactly of the fixed
cocharacters, by applying the universal property to maps from
$\mathbb G_m$. Thus
$$
0\longrightarrow X_*(C)\longrightarrow X_*(A)
  \xrightarrow{d_*-1} X_*(A)
$$
is exact. Flatness of $\mathbb R$ over $\mathbb Z$ preserves the
injection and exactness in the middle, proving the real assertion.
