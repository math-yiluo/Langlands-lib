# Reciprocity on a single induced root torus

The root characters and Weil cochains of Mœglin–Waldspurger I.2.2,
pp. 30–33, involve local reciprocity over the root fields. For a field
$L/F$ and a homomorphism $p$ from a topological group $W$ to the Galois
group of $\Omega/F$, the complex dual coordinates are indexed by
$F$-embeddings of $L$ in $\Omega$. The action permutes coordinates by
precomposition with the inverse action on the index.

Fix an embedding $j$. For a continuous cocycle, evaluation at $j$ on
its stabilizer is a continuous character, since the permutation fixes
that coordinate. The module descends this character to the quotient by
the closed commutator subgroup. `value` evaluates the result on a given
homomorphism $\rho$ from $L^\times$ to that quotient. For the reciprocity
interpretation $W$ is the Weil group and $\rho$ is the Artin map for the
root field. The construction takes this map as input and works for either
convention if the same convention is used throughout.

`pairing` gives the ordinary torus pairing in the two-term complex
notation. Fixed geometric points are diagonal by `exists_diagonal` under
the field tower, normality and Galois hypotheses. This gives the first
argument of `value`. Multiplicativity on the right and invariance under
coboundaries can both be checked on a lift of the Artin image to the
stabilizer. Indeed, the two evaluations at $j$ in a coboundary cancel.
`pair_diagonal` records the resulting formula on root field elements.
