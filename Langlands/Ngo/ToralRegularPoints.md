# Geometric lifts of regular points

`Langlands.Ngo.ToralRegularPointsStatement` states the pointwise consequence
of the Weyl covering in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§1.1, printed pp. 8–9. It uses a finite reduced based root datum on full
finite free lattices and a field `k` satisfying `GoodCharacteristic k b`.

Let $K$ be a separably closed field over $k$. A regular point is given by a
$k$-algebra homomorphism $a:B^W\to K$ taking the discriminant to a nonzero
element, where $B$ is `toralAlgebra k X`. The statement gives a lift
$x:B\to K$ restricting to $a$. For any two such lifts $x,y$ there is a unique
$w\in W$ with $x\circ\mathrm{toralAction}(w)=y$. This is a right action on
lifts by direct precomposition. The corresponding left action uses $w^{-1}$.
Separably closed fields suffice for this formulation because a nonempty finite
étale scheme over such a field has a rational point.
