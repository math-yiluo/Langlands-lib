# Galois action on characters of the extended pinning

Use towers $F\subset E\subset L$ and $F\subset K\subset L$ with the same map
from $F$ to $L$. For a commutative group scheme $T$ over $F$, `ScalarPinning.pull`
sends characters of $T_E$ to characters of $(T_K)_L$. It first extends to
$T_L$ through $E$ using `towerCharacterOf`, then identifies $T_L$ with
$(T_K)_L$ by the tower isomorphism. This is the character comparison needed
for the full square of fields.

* `pull_comp` gives naturality with respect to a map of the original groups.
  It follows from naturality of the tower isomorphism and compatibility of
  character base change with precomposition.
* `pull_tower` writes the same comparison using the composite map of spectra
  through $K$ in place of the direct map from $\operatorname{Spec}L$ to
  $\operatorname{Spec}F$. The proof substitutes the equality of these base
  maps into the two tower comparisons.
* If $\sigma\in\operatorname{Aut}_F(E)$ and $\tau\in\operatorname{Aut}_K(L)$
  act compatibly on $E\to L$, `pull_galois` proves that the comparison
  intertwines their actions. This uses `towerCharacterOf_transport` for the
  tower through $E$ and `characterTowerEquiv_galoisRepresentation` for the
  tower through $K$.

When $L/E$ is algebraic, `datum_weight` and `coordinates_weight` identify
this comparison with the weight map on the transported pinning and its Levi
coordinates by associativity of composition. For an affine group locally of
finite type, `action` specializes equivariance to the ordinary Galois action
on the root datum. `index` follows from `RootHomStar.index_intertwine`, which
uses injectivity of the root map. Since neither of the two transports changes
the simple root indices (`support`), `based` carries preservation of the
chosen base from the original automorphism to the upper one.
