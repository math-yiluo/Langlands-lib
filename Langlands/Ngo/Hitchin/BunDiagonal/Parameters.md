# Coordinates on the parameter scheme and its tests

For an affine parameter $T$ put $R=\Gamma(T,\mathcal O_T)$. A `Test` records
a choice of coordinates $C$ on a scheme $S$ over $T$ with the corresponding
map $R\to C$. `standard` uses the global functions on $S$. For a $k$-algebra
map $d:R\to D$, `realize` views $\operatorname{Spec}D$ over $T$ via the
canonical isomorphism for affine schemes, and `specTest` uses $D$ as its
coordinates. Finite presentation of $d$ gives local finite presentation of
this structure map by the affine criterion.

`Test.pull` and `Test.lift` pass between maps from $S$ to this spectrum
over $T$ and $k$-algebra maps from $D$ to $C$ over $R$. The first uses
pullback on global functions and the second uses the global sections and
spectrum adjunction. `mainGrid` and `Test.grid` record the product squares
for $T$ and an affine test, the latter by pasting pullbacks. `Test.change`
and `Test.map` supply the morphisms of squares induced by the structure
map and a morphism into the spectrum respectively.
