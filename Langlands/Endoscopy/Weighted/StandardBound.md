# A bound for the standard change of characteristic

Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §8.7, p. 1817, transfers the standard identity at
fixed residue cardinality. For the source we use the local formulation
of Halleck-Dubé, Theorem 16.6, p. 152. The construction below is conditional
on that assertion, the geometric model inputs, the weighted facet comparison,
the ordinary class kernel description and the toral support bound.

`standardBound N Γ` chooses a cutoff from `standard_prime_bound`.
For every prime above it, `standardBound_spec` gives both the uniform
`WaldspurgerGood N` condition and coprimality with the order of the finite
splitting quotient. The first yields coprimality with the absolute Weyl
group order for character rank at most $N$. Neither a choice of local
field nor a particular regular parameter enters the bound.

`RootInduction.PositiveModels` collects the positive characteristic
inputs for the ordinary pair and every reachable induced pair. These are
the local model, rational pinned representatives, height coordinates and
normalized family constructions in `LocalModelInputs`, and the inducing
character on the ordinary pair. The identity of weighted integrals is a
separate hypothesis.

`LocalData.of_positive_models` applies `normalized_data` to these inputs.
It requires invariant directions cutting out the ordinary Levi and
selecting a chamber within it, a stable chamber for the endoscopic Levi,
and a common invariant Euclidean frame. The construction passes the
directions to the induced pairs and uses the fact that each induced
Weyl group order divides the ambient Weyl group order. The resulting
source has the same diagram as the
normalized target. `of_positive` then transports the integral equations,
including the stable subtractions, to all regular target parameters.

`LocalData.of_laurent_large` uses the Laurent series field over the actual
residue field of the target with the transported unramified quotient. Its
characteristic is the residue characteristic, which is prime. The bound
is taken at the actual character rank. The source and target have the
same universe level, so one ordinary kernel assertion suffices for both.
Only the target needs the support bound for nonintegral parameters.
