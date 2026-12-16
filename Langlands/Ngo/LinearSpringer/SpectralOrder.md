# The order and the generic spectral algebra

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §3.6, end of printed p. 45 and §§3.6.2–3 on p. 46
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
uses the monic characteristic polynomial of a point on the geometric disc.
Write $O=K[[t]]$ and $F=K((t))$. Here $t$ is the disc parameter. We use $Z$
for the polynomial variable denoted by $t$ in the source.

In `Langlands.Ngo.LinearSpringer`, for a polynomial $P$ over $O$,
`B P` is $O[Z]/(P)$ and `E P` is $F[Z]/(P_F)$, both implemented with
`AdjoinRoot`. `genericPolynomial P` is $P_F$ under the standard map $O\to F$.
`orderMap P` maps coefficients by that map and preserves the distinguished
root. `normalization P` is the subalgebra of elements of `E P` integral over
$O$. For monic $P$, `orderToNormalization P hP` restricts the codomain of
`orderMap P` using finiteness of the monogenic algebra.

`normalizationQuotient P hP` is the module quotient by the image of this last
map. `normalizationModule` and `normalizationTower` restrict scalars along
$K\to O$ and induce the coefficient action on this quotient. `delta P hP`
is its $K$-dimension computed by `Module.finrank`. `Branch P` is the type of
connected components of the prime spectrum of the ring of integers.

`SpectralOrderStatement` states the first structural properties. For a monic
polynomial of positive degree with separable $P_F$, the order is finite free
of that rank, its two maps are injective, the scalar extension $F\otimes_O B$
is identified with $E$ compatibly with the order map, and $E$ is étale of
the same dimension. Membership in the ring of integers is equivalent to
integrality over $B$ via the given embedding. This characterization uses
transitivity of integrality. These properties apply over an arbitrary field
$K$, including the geometric coefficient field of the source. The statement
requires no separability on the closed fibre. It leaves the finiteness of the
normalization, the valuation maps and the numerical formula separate.
