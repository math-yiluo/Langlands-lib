# Equivariant and locally symmetric global Hecke spaces

`Langlands.Stabilization.Global.HeckeData` gives coordinates for the **full adelic** Hecke module of Arthur, *The Endoscopic Classification of Representations*, §3.1, pp. 121–126 and 129. The applied groups are connected reductive groups over a number field, including the identity component of a triplet (3.1.3). The definitions work on the adelic points of any affine group scheme over a number field in `Type`.

## Coordinates and central character

Write $A=G^0(\mathbb A_F)$. In the left chart $x\mapsto x\theta$ a test is an actual function $f:A\to\mathbb C$. Thus left translation uses $k^{-1}x$ and right translation uses $x\theta(k)$, as in the component model of [TwistedGroup](../Conventions/TwistedGroup.md). The continuous automorphism `θ` can be the identity. The data include a closed central subgroup $X\subset A$ fixed pointwise by $\theta$, a continuous character $\chi:X\to\mathbb C^\times$, a compact subgroup $K_\infty$ of the infinite adelic group and a compact open subgroup $K_f$ of the finite adelic group.

The submodule `D.space` imposes all of the following on $f$.

* `IsAdelicSmoothFunction` requires continuity, smoothness of each infinite slice in the plot model, and an open right stabilizer in the finite factor.
* `D.CompactMod` requires support in $CX$ for some compact subset $C$ of $A$.
* The central law is $f(xz)=f(x)\chi(z)^{-1}$ for $z\in X$.
* There exists a `D.Bound` satisfying `D.HasBound` for $f$.

For the automorphic application one chooses the stipulated maximal compact subgroups and a central datum with the rational triviality and cocompactness conditions of p. 122, with the modifications on pp. 125–126 for the triplet. The space of functions itself makes sense without those additional conditions. Neither the automorphic character $\omega$ of the triplet nor a choice of quotient measure is needed to define the functions. The domain here has no height constraint. In particular a test on a height slice requires a comparison with the restriction of these functions.

## Uniform Hecke type

A bound consists of an open subgroup $U\subset K_f$ of the finite adelic group and a finite-dimensional subspace $B\subset\mathbb C^{K_\infty}$. The finite actions by $U$ on both sides must fix $f$. For every $x$, the two functions of $k\in K_\infty$ given by $f(k^{-1}x)$ and $f(x\theta(k))$ must belong to the same $B$. The embeddings of the two adelic factors in $A$ are implicit here.

This is a matrix coefficient description of the finiteness on p. 129. For a finite list of compact types one can take $B$ to be the sum of their matrix coefficient spaces. More generally the finite-dimensional bound implies that the translates span finite-dimensional spaces, by expanding each function of $k$ in a fixed basis of $B$. Conversely a finite-dimensional span of translates provides a finite list of coefficient functions of $k$ by expressing the translates in a basis. Taking the sum of the two bounds works for both sides. The definition allows arbitrary finite-dimensional bounds without requiring an enumeration of irreducibles. Addition uses the sum of the coefficient spaces and the intersection of the open levels. Thus one may keep a bound fixed when expressing uniform finiteness in the spectral expansion.

## Level and symmetry

`D.atLevel L S` imposes bi-invariance under `CanonicalSelectedTrace.outside L S` in the same chart. Here $S$ lists the displayed finite places, with the archimedean places always displayed. Elements of the subgroup are the identity there and at $S$, and lie in $L_v$ elsewhere. At good places one takes the hyperspecial groups of Arthur §3.3, p. 139. The definition permits arbitrary open local subgroups and makes no claim about the existence of hyperspecial choices.

For a family `σ` of continuous local automorphisms, `D.symmetric σ` is the submodule of `D.space` on which replacing $x_v$ by $\sigma_v(x_v)$ while keeping all other coordinates fixed leaves $f$ unchanged, for every place $v$. In Arthur §3.4, p. 146, one uses the chosen outer automorphisms for the even orthogonal case and the identity family elsewhere. Both level and symmetry are submodules of the same function space, so their intersection imposes both conditions.
