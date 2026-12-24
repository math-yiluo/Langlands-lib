# Galois action at the generic point of a support

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of
Proposition 7.7.4, the generic stalk on an open of a support is used as
a representation. To test monodromy on the [chosen geometric
stalk](GenericStalk.md) by field automorphisms, we need surjectivity
for that exact choice of point. This is an auxiliary application of
the connected-cover criterion for surjectivity on fundamental groups.

For $f:\operatorname{Spec}K\to Y$ with $Y$ connected,
`galoisToAut_surjective` assumes that every connected finite étale
cover of $Y$ stays connected over $K$. It proves that the automorphisms
of $\overline K$ over $K$ act through the full automorphism group of
the fibre functor based at $\operatorname{Spec}\overline K\to Y$.
The [surjectivity theorem for paths](../../Correspondence/Laumon/GenericPathHomSurjective.md)
first lifts a loop to a loop over $K$. To use `fieldGaloisToAut_isHomeomorph`
we do this at the algebraic closure of a separable closure $\Omega$ of
$K$. We transport the loop by the fibre isomorphism induced by a
$K$-isomorphism $e:\overline\Omega\simeq\overline K$. Conjugating the
lifted field automorphism by $e$ then realizes the original loop.
The proof checks equality on points by composing their maps with the
first projection of the pullback. This argument works over imperfect
fields as well.

`genericGaloisPath` uses $K=\kappa(b)$ with the residue field map.
For $Y$ irreducible, locally Noetherian and regular and $b$ its generic
point, `genericGaloisPath_surjective` applies the criterion. Regularity
gives integrally closed local domains, so [connectedness over the generic
point](../../AlgebraicGeometry/FiniteEtale/GenericFiberConnected.md)
applies to the residue field map.
