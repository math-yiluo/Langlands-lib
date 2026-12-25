# Factoring a rational orbit and its lifts

`unipotentFactorization` proves `UnipotentFactorizationStatement`.

First, any element of an orbital class generates the same orbit. Match
the component tags, then translate the central multiplier and the
conjugator in the description of the orbit. In one direction compose
with the given multiplier and conjugator, in the other compose with their
inverses. Conjugation fixes each embedded torus element by `conj_embedAt`.

Write $x$ for the given rational representative and $s$ for its
semisimple part. The semisimple class of the orbital index contains the
localization of $s$. As the index is unipotent, this localization is the
image of a torus element. Its inverse translates the localization of $x$
to that of $u=s^{-1}x$ within the same orbit. No choice of a rational
torus preimage is required.

The rational Jordan decomposition shows that $u$ is unipotent. The
specified local decompositions do the same at the places of $V$.
`unipotentBounded` gives boundedness outside $V$. Apply
`RationalOrbit.ofUnipotent` at $V$ to construct the original class. It
contains the localization of $u$ at $V$ by `mem_orbitalClass`, and its
orbital index is unipotent by `mem_Γunip_of_one`, since the semisimple
part of the constructed orbit is the identity. For
$S\setminus V$, choose compact subgroups containing the local images of
$u$. Their compact product contains all integral powers of the tuple,
so the tuple is bounded modulo the torus with multiplier one. Use its
orbit under the full group and central translations as the added class.

The product class contains the localization of $u$ by `productClass_mem`,
so it equals the given orbit. To see uniqueness, express the product of
the orbital index and the added class in two ways by `pair_eq` and
`pair_orbital`. Comparing the single coordinates identifies the result
with the orbital index of the product class. Injectivity of the indexed
product and of the original orbital embedding now gives injectivity on
pairs of classes. Finally choose the two classes at every label of the
family. Keep the original lifts and use pointwise uniqueness to identify
both functions in any other splitting of the same family.
