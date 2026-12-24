# Extending generic intertwiners by a test on ordinary stalks

The proof of Proposition 7.7.4 in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, uses operators on a generic representation to study
specialization on a larger support. The following criterion describes
the monodromy input to the [intermediate extension construction](IntermediateCaps.md)
in terms of ordinary stalks of the perverse objects.

`RealizesResiduePull` fixes an ordinary stalk degree $m$ of a perverse
object $K$, a representation $\psi$ and an identification $e$ of this
stalk with the representation space. For every automorphism of the
chosen algebraic closure over the residue field, the pullback on sections
must agree under $e$ with some operator $\psi(\gamma)$. For the action
on a direct sum restricted along a homomorphism $\varphi$, `of_columns`
checks this by equality of all coordinates. The same $\gamma$ must work
on every column and vector for a given automorphism.

On a regular irreducible locally Noetherian open at its generic point,
with lisse ordinary cohomology and $m=-d$, `RealizesResiduePull.comparison`
constructs a single comparison which commutes with every perverse
endomorphism and under which the representation covers monodromy.
It substitutes the degree equality and uses the [natural generic
comparison](GenericStalk.md) and its [Galois action formula](ResidueMonodromy.md).

`HasIntermediateCaps.of_residuePull` takes a regular open $U$ of
dimension $d$ over a field with the compactness and Noetherian hypotheses
of [the lisse lifting theorem](GenericIntertwiners.md). It assumes an
intermediate extension functor, an object without boundary whose
restriction has lisse cohomology, identifications of the generic row
and all specialized rows with one common shift $r$, and common cap
endomorphisms. In generic row degree $n$ it requires $n+r=-d$ and the
residue pullback test. Applying `comparison` to regular monodromy gives
both hypotheses for `HasIntermediateCaps.of_regular`. Thus the unique
lifting condition for every generic intertwiner follows. Constructing
the geometric cap endomorphisms or verifying the residue pullback test
for a particular representation still requires additional input.
