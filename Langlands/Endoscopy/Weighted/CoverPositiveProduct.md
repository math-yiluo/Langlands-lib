# The central product on positive subgroups

This is a derived index calculation for the measure comparison of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146. It treats compact subgroups for which the topologically unipotent elements form subgroups. For instance this holds for compact subgroups of tori, including ramified tori.

Write \(f(a,b)=z(a)i(b)\) for the central product of a `CoverReduction` with `PowerData`, \(W\) for its integral central subgroup, \(U\) for a compact subgroup containing \(z(W)\), and \(V=i^{-1}(U)\). Assume \(V\) is compact. With \(D^+\) the topologically unipotent part of \(D\), `positive_bijOn` proves

\[
 W^+\times V^+\ \xrightarrow{\ f\ }\ U^+
\]

is bijective. In particular the hypotheses do not require a reductive integral model for either stabilizer torus.

The section of the \(n\)-th power on points defines a continuous map `lift` by projecting the scheme morphism to the two factors. Its composites with \(f\) are \(n\)-th powers. It preserves the identity and commutes with powers, so it carries topologically unipotent points to topologically unipotent pairs. A sufficiently large \(p\)-power of the first coordinate lies in the open subgroup \(W\). The toric special fiber of the center then implies that the first coordinate itself lies in \(W\).

Continuity and multiplicativity of \(f\) give the forward inclusion. Applying `lift` to equal images gives equality of \(n\)-th powers in each source factor, hence equality by `PositiveLevel.pow_bijOn`. For surjectivity take an \(n\)-th root inside \(U^+\), then lift it. The central coordinate is integral by the preceding argument. Cancelling its image inside \(U\) places the second coordinate in \(V\).

Finally `positive_mass` applies `kernelIndexRatio_of_bijOn` and multiplicativity of relative indices on products. The kernel order divided by the image index for \(W\times V\to U\) is

\[
 \frac{[W:W^+][V:V^+]}{[U:U^+]}.
\]
