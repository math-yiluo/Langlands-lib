# Proof of the functorial duality of the localization kernels of tori

`Langlands.Stabilization.Elliptic.torusShaDuality` proves `TorusShaDualityStatement` (see
[TorusShaDuality](TorusShaDuality.md)): for a morphism $p : T \to D$ of tori over a number field
$F$, the dual localization kernels are finite, and there are bijections
$u : \ker^1(F, T) \simeq \operatorname{Hom}(\ker^1(F, \hat T), \mathbb C^\times)$ and
$v : \ker^1(F, D) \simeq \operatorname{Hom}(\ker^1(F, \hat D), \mathbb C^\times)$ sending the trivial
class to the trivial character and satisfying $v(p_* a)(b) = u(a)(\hat p_* b)$. This is the duality
of R. E. Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), (3.4.5.1), whose proof
follows J. Tate, *The cohomology groups of tori in finite Galois extensions of number fields*
(1966).

The module first proves the statement assuming `NumberFieldHasseKernelGaloisStatement` and
`RealFundamentalClassStatement` (`TorusShaDualityProof.torusShaDuality`), and then applies it to
the Library proofs `GroupScheme.numberFieldHasseKernelGalois` and
`ClassFieldTheory.Global.realFundamentalClassStatement`.

## The bijections

For a torus $T$ split by a finite Galois subextension $K \subseteq \bar F$ and equivariant
coordinates $e$ on its cocharacters over $K$ with values in a module $M$ carrying a Galois
representation $\rho$, `charEquiv` is the composite

$$\ker^1(F, T) \xrightarrow{\ \text{Galois class}\ } \operatorname{GaloisKernel} T \simeq
(C_K \otimes X_*(T))^G / \operatorname{im} (J_K \otimes X_*(T))^G \simeq
\widehat{\operatorname{kerOne}\,\rho},$$

using `TorusShaAssembly.hasseGaloisEquiv`, `TorusShaBridge.galoisKernelEquiv` and
`TorusShaFinite.cokernelCharEquiv`. `charEquiv_eq`, `cokernelCharEquiv_apply`,
`exists_galoisKernelEquiv_eq` and `charEquiv_apply` compute it: the value at a torsor class $a$ and
$c \in \operatorname{kerOne}\,\rho$ is the character pairing of
[TorusShaPairing](TorusShaPairing.md) between the class corresponding to $c$ and the homology class
of any invariant idèle-class tensor with the Galois class of $a$. `galoisKernelEquiv_mk` and
`galoisKernelEquiv_zero` evaluate `galoisKernelEquiv` on representatives, `galoisClass_trivial`
shows that the trivial torsor class has the neutral Galois class, and `finite_kerOne` deduces the
finiteness of `kerOne` from the finiteness of first homology (`TorusShaPairing.finite_H1`).

## Naturality

`cokernelHomologyEquiv_natural` is the naturality of the image computation with the standard
places (`TorusShaNatural.cokernelEquiv_natural`), and `evalFixed_natural` and
`galoisKernelEquiv_natural` the naturality of the Galois description of the cokernel, from
[TorusShaGaloisNatural](TorusShaGaloisNatural.md).

## The proof

In `TorusShaDualityProof.torusShaDuality`, a common finite Galois splitting field $K$ of $T$ and
$D$ is obtained from the Library's `AdelicLocalization.split_larger` and
`WeilProductRestriction.isSplitTorus_of_le`. The coordinates for $T$ are
`TorusShaLattice.latticeEquiv`, and those for $D$ are `latticeEquiv` followed by the given $e^{-1}$;
their equivariance follows from `latticeEquiv_galois` and the hypothesis on $e$. The bijections are
`charEquiv` for $T$ and for $D$; they send the trivial class to the trivial character by
`galoisKernelEquiv_zero` and `galoisClass_trivial`. For the adjointness, let $x$ be an invariant
idèle-class tensor with the Galois class of $a$. By `galoisKernelEquiv_natural` and
`TorusShaGaloisNatural.galoisClass_map`, its image under $p$ has the Galois class of $p_* a$; the
naturality of the image computation and of the character pairing
(`TorusShaPairingNatural.shaCharEquiv_natural`) reduce the identity to the compatibility of the
pullback along the cocharacter map of $p$ with `coeffMap f 1`, which is
`TorusShaPairingNatural.kerOneEquiv_natural` with the hypothesis on $f$ rewritten by
`TorusShaLattice.latticeEquiv_latticeMap`.
