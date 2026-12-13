# Irreducibility of a given limit from regular seeds and primary round trips

This is a derived reduction for Knapp, *Representation Theory of Semisimple
Groups* (1986), Theorem 12.26(a),(b), printed pp. 460–462. It follows the
multiplicity-one argument on p. 462 and uses the tensoring functor of
§X.9, p. 378. It concerns a given Hilbert representation satisfying
`IsLimitOfDiscreteSeries`, including its particular translation witnesses.

`isIrreducible_limit_of_regularSeed_primaryRoundTrips` assumes a connected
group and a nondegenerate parameter. Two inputs remain hypotheses.

* For discrete series with regular parameter in the specified chamber, the
  canonical Harish-Chandra module has the scalar central character and the
  lowest compact highest weight prescribed by that parameter.
* For translation from such a discrete series at $\lambda+\mu$ to $\lambda$
  with the given integral dominant shift and an irreducible finite factor
  of lowest weight $-\mu$, the translated module has `HasPrimaryRoundTrips`.
  This says that for each simple quotient, translating it back and then
  forward has primary composition factors of the same simple type.

The proof uses the witnesses of the limit predicate. Uniqueness of the
compact action follows by restriction from the group, and uniqueness of
the Lie action follows from the derivative condition. Thus the tensoring
image uses the canonical actions. The compact Cartan characterization
identifies the character in the image condition with the one at $\lambda$.

Since both summands are dominant and their sum is regular, its positive
system is exactly the chosen $\Delta$. The lemma
`isAnalyticallyIntegral_sub_rho_of_regular_shift` therefore recovers
integrality of $\lambda-\rho$ in this chamber by subtracting $\mu$ from
$\lambda+\mu-\rho$. The compact Cartan makes the norm-one group the whole
group. Unitarity and irreducibility of the discrete series give admissibility
and irreducibility of its Harish-Chandra module.

`hasLowestCompactCartanHighestWeight_of_finite_translation` now gives
multiplicity one at $\lambda+\rho-2\rho_K$. Combined with the round trip
hypothesis this yields irreducibility by
`GKModule.isIrreducible_translation_of_compactHighestWeight_finrank_one`.
Finally `GKModule.tensoringImageEquiv` restricts the injective intertwiner
to its prescribed range, giving a linear equivalence onto the translated
module. In `GKModule.isIrreducible_of_isTensoringImage` the image under
this equivalence of any stable subspace is stable and hence
zero or the whole module, which proves irreducibility on the original
Harish-Chandra space. The proof uses no unitarity hypothesis on the limit.
