# The subrepresentation theorem for an idempotent parabolic

`Langlands.GodementJacquet.SimpleAlgebra.idempotentParabolicSubrepresentation`
proves [IdempotentParabolicSubrepresentationStatement](IdempotentParabolicSubrepresentationStatement.md).
Let \(F\) be a finite extension of \(\mathbb{Q}_p\) with its local-field topology,
let \(B\) be a finite-dimensional central simple \(F\)-algebra with its module
topology, and let \(e \in B\) be an idempotent distinct from \(0\) and \(1\).
An irreducible admissible complex representation \(\pi\) of \(B^\times\) with
nonzero Jacquet module along \(U_e = 1 + eB(1-e)\) embeds into the normalized
induction `idempotentInduced F he σ₁ σ₂`. The factors \(\sigma_1\) and
\(\sigma_2\) are irreducible admissible representations of \((eBe)^\times\) and
\(((1-e)B(1-e))^\times\), respectively, with the module topologies on the
corners.

## Proof

1. The compact Iwasawa factorization `idempotentParabolicIwasawa` provides
   compact representatives for \(P_e\backslash B^\times\). The
   [Levi comparison](IdempotentParabolicLevi.md) gives the semidirect
   decomposition of \(P_e\), the modulus-one property on \(U_e\), and the
   continuous group equivalence from the Levi to the product of corner units.
2. The hypothesis on the relation span makes the normalized Jacquet module
   nonzero. Its underlying vector space is the coinvariant quotient, with the
   Levi action twisted by the inverse half-modulus. The
   [contraction basis](IdempotentParabolicContraction.md) and
   `isAdmissible_jacquetFunctor_obj_of_iwahoriContraction`
   give admissibility of this normalized module.
3. `CuspidalEmbedding.exists_irreducible_quotient_embedding` uses compactness of
   the parabolic quotient to pass finite generation from \(\pi\) to its Jacquet
   module. An irreducible quotient \(\tau\), transported to the product of the
   corner groups, gives an injective intertwiner into normalized induction
   by first adjointness. The transported Jacquet module is admissible, so
   \(\tau\) is admissible by the averaging proof of
   `isAdmissible_of_surjective`, using a compact open subgroup inside each open
   subgroup of the product.
4. `admissibleProductFactorization` writes \(\tau\) as the external tensor of
   \(\sigma_1\) and \(\sigma_2\). The equality `parabolicCornerHom_eq`
   identifies the inflated actions on \(P_e\). Both induction constructions
   use the same half-modulus, so the tensor equivalence gives an equivalence
   of the twisted coefficient representations by `twistEquiv`. Applying
   `Induction.smoothInducedEquiv` and composing with the adjoint intertwiner
   gives the required injective map.

## Source

R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes
in Mathematics 260, Springer, 1972. Retained source
`godement-jacquet-1972-zeta-simple-algebras`, SHA-256
`86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568`.
The quotient and orbit map are in the proof of Proposition 2.12, printed
pp. 25–26. The tensor factorization is (2.8), printed p. 10, and the
induction normalization is (2.8.1), printed pp. 11–12. The Lean proof uses
normalized first adjointness for the orbit map and obtains admissibility from
the contraction theorem and passage to the quotient. Printed page numbers are
PDF page numbers minus ten.
