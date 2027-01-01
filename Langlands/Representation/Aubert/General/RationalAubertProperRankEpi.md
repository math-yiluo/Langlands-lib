# Epimorphisms from the Aubert square on proper ranks

`RationalAubertProperRankEpiStatement` is an internal formulation of the map needed to compare the square of the connected rational Aubert functor with the identity away from the full rank. This file states the proposition and does not prove it.

Let $k$ be a nonarchimedean local field and $G$ a connected reductive $k$-group, with its affine structure. Choose a maximal split torus $i$ and a generic cocharacter $\nu$. Use a linear order and a finite enumeration of the simple roots $\Delta$ for these choices. Write $D$ for `rationalAubertFunctor` on smooth complex representations of $G(k)$.

For each natural number $t<|\Delta|$, let $j_t$ include the full subcategory `rationalFiniteRank` into smooth representations. Its objects have finite length and satisfy `rationalAubertRank` at $t$. The assertion is that there exists a natural transformation

$$D^2\circ j_t\longrightarrow j_t$$

whose component at **every** object is an epimorphism in the ambient category. Naturality includes maps between nonsimple objects. The transformation can be chosen separately for each rank. For $\Delta=\varnothing$ there are no proper ranks.

This formulation comes from restricting a putative natural isomorphism in `RationalAubertFunctorInvolutivityStatement` to a single rank and keeping only its forward map and surjectivity. The reason to isolate surjectivity is that an exact functor on finite-length representations taking irreducibles to irreducibles preserves length. Under these hypotheses on $D$, an epimorphism from $D^2 X$ to $X$ has zero kernel by additivity of length.
