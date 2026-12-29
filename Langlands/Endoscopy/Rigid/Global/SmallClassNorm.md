# Small idèle class norms modulo powers

Let $E$ be a number field in the algebraic closure of a number field $F$, with $F\subseteq E$. For each $n>0$ and neighborhood $U$ of the identity in the idèle class group $C_E$, `smallClassNorm` produces a finite Galois extension $L/F$ in this closure containing $E$, with
$$
  N_{L/E}(C_L) \subseteq U C_E^n.
$$
The two scalar tower conditions in `SmallClassNormStatement` express compatibility with the chosen field inclusions. This auxiliary statement supplies the approximation needed to remove lattice norm corrections in the global rigid degree-one comparison.

The quotient $C_E/C_E^n$ is profinite by `ideleClassPowerQuotientProfinite_proof`. The open quotient map takes $U$ to a neighborhood of one. Pick a clopen neighborhood inside its image and then an open subgroup inside that clopen neighborhood, using compactness of the quotient. Its inverse image $H$ in $C_E$ is an open subgroup contained in $UC_E^n$.

By `openSubgroup_finiteIndex`, $H$ has finite index. For the class field $K/E$ of $H$, the kernel of the arithmetic Artin map equals $H$ by `arithmeticFiniteArtin_classField_ker` and equals $N_{K/E}(C_K)$ by `arithmeticFiniteArtin_ker_ideleClassNorm`. Embed $K$ over $E$ into the chosen algebraic closure of $F$ and take its normal closure $L$ over $F$. Transitivity of the idèle class norm gives $N_{L/E}(C_L)\subseteq H$, as required.
