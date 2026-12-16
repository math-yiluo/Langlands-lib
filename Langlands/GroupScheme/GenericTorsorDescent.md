# Descent of invariant morphisms from generically free covers

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), pp. 92–93, proof of Lemma 5.2.2, obtains a characteristic
parameter from a Weyl equivariant toral map. The composite with the
toral quotient must descend along a cover that is a torsor only over an
open. The parameter scheme in this moduli problem can be nonreduced.

`Langlands.GroupScheme.SchemeAction.GenericTorsorDescentStatement`
formulates the descent step for a smooth family $X\to S$ and a finite
flat morphism $P\to X$ with an action of a group scheme $W/X$. Suppose
$U\subset X$ is open and dense in every fibre over $S$. The predicate
`IsTorsorOn` asks that every point of $U$ have a preimage and that any
two lifts of a map $R\to U$ differ by a unique element of $W(R)$, for
every scheme $R$ over $U$.

The assertion is that $P\to X$ is surjective and every invariant
$X$-morphism $P\to C$ with $C$ separated over $X$ is the composite of
$P\to X$ with a unique section $X\to C$. In the cameral application
$X$ here is the whole curve family and $C$ is the characteristic scheme
pulled back to that family.

A way to establish the descent condition is to compare the two maps
$P\times_X P\to C$. They agree over $U$ by the transporter property.
The relevant density for their closed equalizer is schematic. Locally
on the smooth family one can seek a function cutting out a principal
open inside $U$, regular as a multiplier on the fibre through the given
point. Flat pullback preserves injectivity of multiplication by a regular
element. This approach uses the smooth fibres and flat cover in place of
any normality condition on $S$. After obtaining equality on the whole
fibre product, faithfully flat descent gives the section.
