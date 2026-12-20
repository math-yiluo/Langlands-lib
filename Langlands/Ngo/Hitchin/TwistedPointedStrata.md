# Pointed strata of the twisted Chevalley bundle

`TwistedPointedStrataStatement` combines Ngô, *Le lemme fondamental pour
les algèbres de Lie* (2010), Proposition 5.2.1, §§5.3–5.4 including
Lemma 5.4.8 (pp. 92–97), and Lemmas 5.6.1 and 5.6.4 (pp. 100–101).
It concerns the universal characteristic in the line bundle twist of
the Chevalley bundle.

## Geometric data

Work over an algebraically closed field in good characteristic on a
smooth proper geometrically connected projective curve $X$. Take a line
bundle $D$ of degree greater than twice the genus, a reduced based root
datum, and a toral twist with dilation and Weyl group scheme. A connected
finite étale surjection $P\to X$ represents the outer torsor by a universal
frame. Write $W$ for the Weyl group and $Θ$ for the finite outer group.
Assume `HasSplitPresentation D (E.twistedBase D)` for the Chevalley
bundle and a finite type scheme representing its sections. The split
presentation is the weighted coefficient condition used in evaluation
and the smooth cameral locus argument.

Use `E.twistedCover D`, the twisted regular open and `W.twistedAction E D`
for the cameral data. For the split cameral curve, the deck sections come
from the universal frame. The function `cameralDelta` uses
`deckCharacterAction α` on the character lattice. It takes the dimension
of the $W\rtimes Θ$ invariants in the tensor product of the toral Lie
space with the global sections of the normalization quotient, as in
Corollary 4.9.4. The statement includes invariance under extension of
algebraically closed fields.

## Normalization and the pointed cover

Over the generically regular base there exists a universal cameral
normalization with separated finite type parameter map bijective on
geometric points. Fix a mark $x$ on $X$ and a lift of $x$ to $P$.
Choosing a toral lift at $x$ gives a finite étale surjection over the
open of regularity at $x$, with the torsor isomorphism for the marked
Weyl action. The map to the generically regular base is étale. The
pointed scheme is smooth and geometrically irreducible over the field.

## Strata and their labels

For any universal cameral normalization the pointed pullback admits
normalization strata. For every radicial stratification of this map
there is a unique labelling by inertia and stabilizer of the marked
component of the normalized split cameral curve, with the specialization
properties in `IsPointedMonodromy`. The pulled back defect is constant
on each stratum. The greatest stratum has pair $(W,W\rtimes Θ)$, where
$W$ is the kernel of projection to $Θ$, and its defect vanishes at every
point. Smoothness of the generic cameral curve and connectedness of the
split cameral curve enter the argument for this conclusion. Neither is
an extra hypothesis on the universal family.
