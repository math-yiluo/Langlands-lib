# Strict descent for the tempered block images

`Langlands.Endoscopy.Tempered.TemperedBlockImageStatement` isolates the
parameter argument for the two character identities in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Lemma 6.3.1, pp. 106–107. There the parabolic is maximal
and its GL parameter is irreducible and conjugate self-dual. Appendix D.2,
pp. 181–182, concerns a proper parabolic with tempered inducing parameter.
The statement here is a derived result about the parameter table.

Take a presented tempered key `x`, a `ProperInduction` for it and a
presentation of its residual key. Assume `BlockModels` in common Weil
coordinates. In these coordinates one model of each block compares, by
change of basis and Weil isomorphism, with the model at every index over
the same field. For example, `StarFieldModels.models` supplies this datum.
The two induction hypotheses give ECR1 for strictly smaller tempered keys
and ECR2 for strictly smaller tempered keys with the residual group index.

The residual key has strictly smaller standard degree, is tempered and
satisfies ECR2. Each GL slot has strictly smaller dimension. Its common
model and all its models at keys over that field have trivial Arthur
special linear action. Hence if an endoscopic key realizes the slot in
the sense of `PairedExtension.BlockImage`, then its standard degree is
strictly smaller, its parameter is tempered and ECR1 applies to it.
A bounded Weil character in the embedding is allowed.

The list of slots may include repetitions and non-self-dual pairs. Only
the implication concerning an individual `BlockImage` uses that relation,
which includes irreducibility and conjugate self-duality. The statement
does not assert existence of such a key for every slot or address transfer
for a reducible GL parameter with both parities.
