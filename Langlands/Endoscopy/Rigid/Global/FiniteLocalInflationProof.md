# Inflation at a chosen finite place

`tateFiniteInflation` proves `TateFiniteInflationStatement`. This is the finite-place comparison used for the second components of Tate's classes in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §3.1. Write $E\subset L$ for the two fields, $w,z$ for the chosen places over $v$ and $p:D_j\to D_i$ for the quotient of the local decomposition groups.

The relative class formation for `brauerInvariantFamily` gives the inflation formula for the local fundamental classes. On normalized cocycles the multiple of the upper class is represented by a pointwise power. The cohomology equality yields the required one-cochain through `map_H2π_eq_H2π_iff`.

The place below the chosen upper place has a completion mapping to the local algebraic closure through the upper completion. This map extends the prescribed embedding of the lower field, so `eq_placeOfAlgHom` identifies the lower place. The decomposition maps commute with restriction by `CompletionTower.decompositionHom_restrictNormal`. Finally the two local Galois group orders are the respective local degrees. Surjectivity of the quotient map and the degree formula for towers identify its kernel order with the relative degree.

Pull back the local cochain along `j.finiteDecomposition` and insert each value in the $z$ coordinate of an idèle, with all other coordinates equal to one. This gives a cochain $b$ on $D_j$. The insertion commutes with the action by `finite_entry_smul`. Let $T$ be idèle inclusion followed by retention of just the $z$ coordinate. By `ideleCoordinate_ideleInclusion` and `ideleCoordinate_ofAdicCompletion_self`, applying $T$ to the lower cocycle amounts to extending its local value along $E_w\to L_z$ and inserting it at $z$. Thus for $c_i,c_j$ the two `Index.tateFinite` cocycles, the local identity gives
$$
T(c_i(pd,pe))\,b(de)
  = b(d)\,(d\cdot b(e))\,c_j(d,e)^{|p^{-1}(1)|},
\qquad |p^{-1}(1)|=[L_z:E_w].
$$
