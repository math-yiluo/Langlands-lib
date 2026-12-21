# Elliptic endoscopic triples and outer automorphisms

`EllipticTripleStatement` formulates the comparison of elliptic data and triples in Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), §§7.1–7.6, pp. 629–631, including (7.6.1). The matrix coordinates use `Endoscopy.Data.EndoscopicDatum` for the untwisted group and the Galois form of the L-group. The ambient group is the quasi-split form, with a `DualModel` identifying its dual tori.

## The global condition

`EllipticDatum` allows a variable central cocycle class. In the notation of `EndoscopicDatum` the actual cocycle $c$ satisfies $sxs^{-1}=c(\sigma)x$ for $(x,\sigma)$ in the endoscopic subgroup. `IsLocallyTrivialAt` requires a single $z\in Z(\widehat G)$ at the place in question such that

$$z c(\sigma)x=xz$$

for every lift of every element of the decomposition group to the ambient L-group. The action on $z$ is independent of the lift. This is the coboundary condition of (7.1.2), or equivalently the requirement that $zs$ commute with the endoscopic subgroup over that place. It is imposed at all finite and real places. At complex places the decomposition group is trivial. A global coboundary would impose a stronger condition. Ellipticity is `EndoscopicDatum.IsElliptic`.

## Data and triples

An `EllipticTriple` also specifies a quasi-split connected reductive group $H$ over $F$ and a `DualModel` for it whose L-group has exactly the given endoscopic subgroup as its matrix group. Thus $\eta$ is the inclusion of the kernel $\widehat H$ into $\widehat G$. The connected centralizer condition on $s$ belongs to `EndoscopicDatum`. The dual torus embeddings for $H$ record the identification with this particular matrix realization.

`EllipticDatum.IsIso` asks that conjugation by $x\in\widehat G$ identify the two subgroups and take $s$ to $s'$ modulo $Z(\widehat G)$, as in §7.3 for elliptic data. These are the conditions of `EndoscopicDatum.IsEquivalence` written so that the two cocycle representatives may differ. For an $F$-isomorphism $e:H\to H'$ of the underlying groups, `Realizes` tests that $x$ induces the inverse of the dual pullback by $e$, up to $\widehat H'$-conjugacy. It checks this on the embeddings of the duals of every maximal $F$-torus carried along $e$. `EllipticTriple.IsIso` requires such an $x$.

The statement asserts existence of a triple over each elliptic datum and finiteness of `EndoscopicDatum.Out`. Every dual isomorphism $x$ is realized by a rational isomorphism. For any two such realizations $(e,x)$ and $(e',x')$, the assertion is

$$e'e^{-1}\text{ is geometrically inner}\quad\Longleftrightarrow\quad x'x^{-1}\in\mathrm{outKernel}(D').$$

On the left `InnerRelated` uses a conjugator over $\bar F$ after base change. The automorphism itself is defined over $F$, which expresses membership in $H'_{\mathrm{ad}}(F)$. On the right `outKernel` is the subgroup acting by inner automorphisms of $\widehat H'$. For automorphisms of a single triple these are the equivalence relations used to compare its automorphisms modulo $H_{\mathrm{ad}}(F)$ with `EndoscopicDatum.Out`.
