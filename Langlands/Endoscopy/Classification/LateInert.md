# The Weil group of the upper completion

`LateInertStatement` concerns an extension of number fields $E/K$ in `Type` and a place $w$ over $v$ which is unramified and has local degree two. It applies in particular to the places in `Late.Places` when $[E:K]=2$.

Suppose $p$ is a projection as in `Late.GeometricAt` and $\eta$ is a quadratic character of $W_v$ with kernel the elements of even degree, as in `Late.UnitaryAt`. Then `Late.InertAt` identifies $W_{E_w}$ topologically with $\ker\eta$. An isomorphism of the separable and algebraic closures over $K_v$ gives the change of Galois projection on the base, preserving Weil degree. In these coordinates the inclusion of the kernel is the Weil map of the completion embedding. In particular a degree $n$ element upstairs has degree $2n$ downstairs.

There is a geometrically normalized reciprocity isomorphism upstairs such that applying $p$ to the included Weil element gives the norm of its upper reciprocity value. For every $x\in W_v$ one has

$$x\in\ker\eta\quad\Longleftrightarrow\quad p(x)\in N_{E_w/K_v}(E_w^\times).$$

This is a derived comparison for the tame line construction at the auxiliary primes of Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Proposition 8.3.1(ii)(b), pp. 237–238. `Weil.Local.extensionWeilMap_range_index` gives the index and `CompletionPadic.extensionResidueDegree_completionPadicAlgHom` gives the degree multiplier. Norm compatibility comes from `Weil.Local.reciprocityUnits_extensionWeilMap`. This comparison identifies the domain and the norm subgroup. It does not assert global automorphic realization or a transport theorem for the ramification filtration.
