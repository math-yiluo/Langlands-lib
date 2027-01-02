# The ordinary dual extension in splitting field coordinates

`LeviFiniteExtensionStatement` supplies ordinary dual data used twice in
`LeviTrianglesStatement`, for the Levi and the ambient group. This is an
auxiliary formulation of the pinned setup in T. Kaletha, *On L-embeddings
and double covers of tori over local fields*, Amer. J. Math. **148** (2026),
§4.1, especially (4.1.1), pp. 1252–1253, §6.2, pp. 1280–1281 and the proof
of Lemma 6.4.3, pp. 1283–1284. The topological exactness and quotient
presentation make explicit the ordinary extension and the center used
in the pushout of Definition 6.4.1(2), p. 1283.

Take a connected reductive group $G$ over a characteristic-zero field $F$
with maximal torus $S$ split by a finite Galois extension $K/F$. Use a
reduced split pairing $P$ for this inclusion, with a base. Write $Y$ for
$X_*(S_K)$ with its Galois action. There is a surjective equivariant
map $l:Y\to N$ with kernel the integral coroot span. This presents the
algebraic fundamental group in the splitting field. The rest applies to
**any** such presentation, retaining the torsion of $N$.

Let $W$ be a $T_1$ topological group with a continuous surjection
$q:W\to\operatorname{Gal}(K/F)$. Use a matrix L-group $L$, a pinned
complex dual group $D$ in $L$, and a pinned Weil section with matrix
coordinate $s$. The section hypothesis includes its multiplicativity,
local constancy and compatibility with the pinning and torus action up to
the Weyl group, as in `IsPinnedWeilSection`.

The statement gives the pinned realization and topological exactness of
`matrixRow L hs.mem`. The kernel is the given matrix dual group, included
as $(g,1)$, and projection takes the second coordinate. The ordinary
`DualExtension` splits by $w\mapsto(s(w),w)$. The embedding $i$ of the
analytic dual torus has matrix coordinate `D.torusEmbedding` and the
center map is
$$
\operatorname{Hom}(N,\mathbb C^\times)\longrightarrow \widehat G,
\qquad z\longmapsto i(z\circ l).
$$
It is an embedding onto the full center with the action over $q$.
Factoring $l$ further through the torsion-free quotient for the connected
center is a separate calculation in `ConnectedCenter`.

Finally there is a locally constant lift $k$ in the dual group whose
matrices are the pinned Tits representatives. Conjugation by the product
of $k(w)$ with the ordinary section carries $i(z)$ to $i(q(w)z)$.
The statement takes the algebraic pinning and the ordinary Weil section
as inputs. The section implementing the relative Levi action in the
ambient group is a different map.
