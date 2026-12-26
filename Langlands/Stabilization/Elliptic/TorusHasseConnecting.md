# The connecting map from Galois-fixed adelic classes to the localization kernel of a torus

The module `Langlands.Stabilization.Elliptic.TorusHasseConnecting` constructs, for a torus $T$
over a number field $F$, the connecting homomorphism of the sequence
$1 \to T(\bar F) \to T(\bar{\mathbb A}) \to T(\bar{\mathbb A})/T(\bar F) \to 1$, where
$T(\bar{\mathbb A})$ are the points over $\bar F \otimes_F \mathbb A_F$ (`OverAdeles`), and shows
that it maps the Galois-fixed classes onto the Galois localization kernel `GaloisKernel T`.
This is the description of $\ker^1(F, T)$ used in J. Tate, *The cohomology groups of tori in
finite Galois extensions of number fields* (1966), and in R. E. Kottwitz, *Stable trace formula:
cuspidal tempered terms* (1984), §3.4.

## The connecting cocycle

`conj` is the Galois action on $T(\bar{\mathbb A})$ through the first factor; `smul_mk` and
`diag_smul` relate it to the actions on $T(\bar{\mathbb A})/T(\bar F)$ (`TorusAdeleQuotient`) and on
the diagonal points, and `diag_injective` shows that the diagonal `geometricDiagonal` is injective
for affine $T$. `FixedClasses T` is the group of Galois-fixed classes. For a point $t$ whose class
is fixed, `value` is the point of $T(\bar F)$ with diagonal image $t\,\sigma(t)^{-1}$
(`exists_value`, `diag_value`), and `cocycle` is the resulting Galois cocycle; `cocycle_mul`,
`cocycle_mul_diag` and `cocycle_of_fixed` give its behaviour under products, under a change of
the lift by a diagonal point (a coboundary), and for fixed points (trivial).
`connecting` is the induced homomorphism from `FixedClasses T` to $H^1(F, T(\bar F))$
(`lift`, `connectingFun`, `connectingFun_eq`), and `connecting_eq_one_iff` is exactness at the
fixed classes: the kernel consists of the classes of Galois-fixed adelic points.

## Local triviality and surjectivity

`cocycle_isLocallyConstant` uses the Library's `TensorGaloisPoint.conjugate_isLocallyConstant`.
For a place with completion $L$, an evaluation $p : \mathbb A_F \to L$ and an embedding
$j : \bar F \to \bar L$, `localProjection_comp_conjugate`, `localPoint_conj` and `localPoint_diag`
compare the local point `localPoint F L T p j` with the Galois actions, and
`isLocallyTrivialAt_cocycle` shows that the connecting cocycle is locally trivial at every place,
with the local point as trivialization. Hence `connecting_mem_galoisKernel`: the connecting map
lands in `GaloisKernel T`.

Conversely, `exists_connecting_eq` shows that every class of `GaloisKernel T` is in the image: the
diagonal image of a representing cocycle is an adelic cocycle whose local components vanish
(`lcClass_eq_one`, `localComponent_eq_one`), so by the Library's localization theorem
`adelicTorusLocalization` it is the coboundary of an adelic point $t$; the class of $t$ is fixed and
its connecting cocycle is the given one.
