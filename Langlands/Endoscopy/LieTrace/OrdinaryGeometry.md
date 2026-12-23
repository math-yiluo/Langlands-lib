# Ordinary Lie algebra diagrams and the relative factor

The definitions interpret [`OrdinaryData`](../LieKernel/Comparison.md) following Waldspurger, *Le lemme fondamental implique le transfert* (1997), §§2.2–2.5, pp. 159–162. The ground field for the comparison has characteristic zero and `K` is its algebraic closure. Some definitions also make sense over more general extensions.

## Diagrams

`OrdinaryContext` uses a standard matrix endoscopic datum over the absolute Galois group. Write \(S=G^*\) for the quasi-split group and \(H\) for the endoscopic group. The splittings and dual torus embeddings specify a map `ell` from the cocharacters of the pinned torus in \(H\) to those in \(S\). The context includes an algebraic inner twist \(G_K\to S_K\) on points and a lifting cochain for the simply connected cover of the derived group of \(S\).

`Rows` tests a rational \(Y\) geometrically. Conjugate it to the pinned torus of \(H\) over \(K\), apply the differential of the torus isomorphism inducing `ell`, and require every root of \(S\) to have nonzero differential there. This definition needs no rational representative in \(G\).

`RegularChart` gives a rational centralizing maximal torus and a Lie coordinate. `ImageAt` uses an admissible rational isomorphism of tori taking the coordinate of \(Y\) to that of \(Z\in\mathfrak s(F)\). A `Diagram` for \(Y,X\) also gives a rational isomorphism from the torus of \(X\in\mathfrak g(F)\) to that of \(Z\). Its differential takes \(X\) to \(Z\), and over \(K\) it is the inner twist followed by conjugation with the image of the specified lift.

## Relative normalization

`FactorChoice` evaluates \(a_\alpha=d\alpha(Z)\) by taking the coefficient of the infinitesimal in a dual number. This choice in §2.3 gives \(d\alpha(Z)/a_\alpha=1\) in every character evaluation of \(\Delta_{II}\). The transported dual element and the splitting invariant give \(I=\Delta_I\).

For lifts \(h,h'\), put \(t_\sigma=h u_\sigma \sigma(h)^{-1}\) and similarly \(t'_\sigma\), in the two inverse images of the tori in the simply connected cover. With the cochain convention of [`InnerForm`](../TransferFactor/InnerForm.md), `RelativeCocycle` takes the image of \((t_\sigma^{-1},t'_\sigma)\) in the quotient by the anti-diagonal center. `RelativeValue` pairs its locally constant cohomology class with \(s_U\) to obtain \(III\), and requires the value \((I/I')III\). There is no fourth term.

`OrdinaryGeometry` requires the prescribed rows, the equivalence between the image relation and existence of diagrams, and realization of each ratio of nonzero factors by such a pair of diagrams. `OrdinaryData.support` already enforces vanishing precisely off the image relation. The common scalar is free. Existence of these choices and independence of the relative factor from auxiliary choices are separate mathematical issues.

## Measures and finite sums

`Compatible` requires three [kernels](../LieKernel/Analysis.md) and compares the forms and exponential measures via the indicated Cartan isomorphisms. The inner identification is tested on all the indicated rational tori. The \(H,S\) condition applies to every `ImageAt`, including those without a lift to \(G\).

`OrdinaryFinite` separately requires finite rational orbit presentations for the forward fibres, the stable classes of rows, the reverse fibres, and the stable classes of their members. In particular the reverse sum in `OrdinaryAt` runs over **rational** classes, each weighted by the reciprocal of the number of rational classes in its stable class.
