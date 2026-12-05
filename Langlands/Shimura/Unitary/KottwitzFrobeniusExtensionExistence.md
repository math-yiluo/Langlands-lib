# Unramified extensions with their arithmetic Frobenius

`Langlands.Shimura.KottwitzLocal.frobeniusExtensionExistence` proves
`FrobeniusExtensionExistenceStatement.{uU}`. For each prime `p` and positive integer `r`, it
constructs a `FrobeniusExtension.{uU} p r` with its local-field data, an embedding in the
chosen algebraic closure, and an arithmetic Frobenius of order `r` whose fixed field is
`ℚ_p`.

## Proof

The proof starts with `finiteUnramifiedFieldOfDegree`, which constructs a finite Galois
intermediate field of degree `r` in the separable closure of `ℚ_p`. Its arithmetic
Frobenius is `finiteUnramifiedFrobenius`, the automorphism whose residue action raises
elements to the cardinality of the base residue field.

Every automorphism of the algebraic closure restricts first to the separable closure
and then to the finite field. Applying `residueHom_restrict` at both inclusions shows
that this restriction intertwines the residue actions. The residue field of the finite
extension injects into the residue field of the algebraic closure. On the latter,
`residueHom_inv_localGeometricFrobenius` computes the action of the inverse of
`geometricFrobenius p` as the base residue cardinality power. Faithfulness of the finite
residue action identifies its restriction with `finiteUnramifiedFrobenius`. The same
compatibility shows that every element of absolute inertia restricts to the identity.

The inertia criterion gives the lifted intermediate field in the algebraic closure the
same canonical ramification index as `ℚ_p`. The degree formula gives ramification index
`1` for `ℚ_p`. The final carrier is the `ULift` of the finite extension into universe
`uU`. The canonical valuation order of `p`, and hence the ramification index, is preserved
by the algebra equivalence between this carrier and the lifted intermediate field.

The Frobenius on the final carrier is obtained by conjugating the finite arithmetic
Frobenius by the `ULift` equivalence. The finite arithmetic Frobenius generates the
Galois group, whose cardinality is the degree. Its fixed elements are fixed by every
power and thus lie in the image of `ℚ_p` by the Galois fixed-field theorem. Degree and
order are preserved by the equivalence. The embedding is the composition of the
`ULift` equivalence and the two field inclusions, and the restriction computation gives
the required compatibility with the chosen geometric Frobenius.

## Source

Serre, *Local Fields* (1979), Chapter III, §5, Theorems 2 and 3 and Corollary 1, printed
pp. 53–55, gives existence of unramified extensions and the comparison of their
automorphisms with those of the residue extensions. The proof uses the published
Teichmüller construction of the finite extension and the residue comparison for the
chosen lift from the local Weil group.
