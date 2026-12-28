# The centers of the simply connected cover and the derived group

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §4.3 (pp. 64–65), lifts through the simply connected cover and then pushes to the quasi-split group. `CoverDiagram G` records a simply connected cover $C\xrightarrow{\pi}D$ of the derived subgroup $d:D\hookrightarrow G$ and an adjoint quotient $p:G\to Q$. `nonempty` obtains both for every connected reductive group over a field.

The module takes $Z_{\rm sc}=\ker(p d\pi)$ and $Z_{\rm der}=\ker(p d)$. The composite $p d\pi$ is a central isogeny with semisimple source and adjoint target, hence realizes the adjoint quotient of $C$. This proves `scCenter_spec` and gives finiteness, surjectivity on algebraically closed points and the point kernel formula. For `derivedCenter_spec` the scheme kernel of the restriction is the preimage of the center of $G$, equal to the center of $D$. The results on derived centers supply finiteness and the central monomorphism into $G$.

`centerMap` is induced by $\pi$ on the two pullbacks defining the kernels. Its first projection gives `centerMap_comp`. Composing with $d$ proves `square`, the commutative diagram of pairs needed to push rigid cocycles from $Z_{\rm sc}\to C$ to $Z_{\rm der}\to G$.
