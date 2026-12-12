# A central-character obstruction to global uniqueness

`Langlands.KazhdanPatterson.KPGlobalLiftCentreObstructionStatement` is a conditional
incompatibility result derived from the definitions in `KPGlobalLiftStatement`,
`KPAdelicDiscreteSpectrum` and `KPCharacterLift`.

Take all the inputs of `KPGlobalLiftStatement`, through the three prescribed local
components of the cuspidal realization. Write $D$ for the adelic cocycle data, $G$
for the corresponding extension and $\sigma$ for the rational lift. Suppose that a
continuous homomorphism $\chi:G\to\mathbb C^\times$ satisfies the following conditions.

* It has modulus one and kills both `kpAutomorphicSubgroup D σ` and the coefficient group.
* At every finite place, its restriction along `kpFinitePlaceTwistedAdelicEmbedding`
  is the pullback along the local projection of a character $\xi_v$ of the ordinary
  general linear group with open kernel and $\xi_v^n=1$.
* Some $z\in Z(G)$ satisfies $\chi(z)\ne 1$.

The conclusion is $\neg$ `KPGlobalLiftStatement`. The hypotheses include an instance
of **all** the input data and this additional character. This statement supplies no
example of either. In particular it does not assert an unconditional counterexample.

## Origin of the implication

The identity `projection_kpTwistedStarMap` puts the local star image in the kernel
of the twisting character. Consequently the relation `IsKPCharacterLift`, which
only tests the covered character on that image, survives twisting. On the quotient,
multiplication by $\chi$ preserves the $L^2$ norm and genuineness. It changes the
central action by the factor $\chi(z)$, which distinguishes the two irreducible
subspaces by Schur's lemma. The uniqueness clause quantifies over both subspaces
because it imposes the same coefficient character and no further central-character
condition. The square-integrability assumptions at the first two places provide
the ellipticity required by that clause.
