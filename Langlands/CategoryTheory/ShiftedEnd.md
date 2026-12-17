# Total ring of shifted endomorphisms

For an object $X$ in a preadditive category with additive integer shifts,
`Langlands.CategoryTheory.ShiftedEnd X` is the direct sum
$$
\bigoplus_{i\in\mathbb Z}\operatorname{Hom}(X,X[i]).
$$
The inclusion `incl X i` puts a morphism in degree $i$. For homogeneous
$f$ of degree $i$ and $g$ of degree $j$, the product $fg$ is the composite
$$
X\xrightarrow{g}X[j]\xrightarrow{f[j]}X[i][j]\simeq X[i+j].
$$
The unit is the identity in degree zero via $X\simeq X[0]$. The ring
structure uses Mathlib's `ShiftedHom.comp` and `DirectSum.GRing`. Its
associativity uses the shift coherence in `ShiftedHom.comp_assoc`.

Given an additive functor $F$ commuting with shifts and an isomorphism
$e:FX\simeq Y$, `ShiftedEnd.map F e` is a unital ring homomorphism.
`ShiftedEndStatement` records the unit and product formulas and the
following functoriality laws.

* On a homogeneous $f$ the map is the composite of $e^{-1}$, $F(f)$,
  the comparison $F(X[i])\simeq(FX)[i]$, and $e[i]$.
* The identity functor with identity comparison gives the identity map.
* Replacing $F$ by $F'$ via a natural isomorphism $\tau:F\simeq F'$
  compatible with shifts, and $e$ by $e\circ\tau_X^{-1}$, leaves the map
  unchanged.
* For $G$ with comparison $d:GY\simeq Z$, the map for $G\circ F$ with
  comparison $d\circ G(e)$ is the composite of the two ring maps.

This construction provides the categorical algebra for pullback on the
cohomology of the tensor unit. Its motivation here is a cup-product
approach to the projective action in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§7.4.2–7.4.5 and Proposition 7.5.1, pp. 117–118 and
122–123. No tensor structure, graded commutativity or comparison with
compact supports is assumed or deduced in this statement.
