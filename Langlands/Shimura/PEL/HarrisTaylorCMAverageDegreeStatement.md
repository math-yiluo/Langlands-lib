# A common degree for the CM average

`InitialPolarization.AverageDegreeStatement` concerns an abelian scheme
with an initial polarization and a rational action of a CM field on a
connected, quasi-separated, locally noetherian base. Given a trace basis,
there are positive integers $n,N$ and an isogeny to the dual of constant
finite flat rank $N$ which represents $n$ times `DualWitness.cmAverage`.

`IsAverageModel` records the positivity, the rational equality, the
isogeny condition and the degree. Its scaling factor can also be a positive
rational number. Keeping the two numbers separate allows the same degree
and the same normalization to be used on distinct fibres.

The statement combines clearing denominators in rational Hom groups,
`DualWitness.cmAverage_isRationalPolarization` on geometric fibres,
fibrewise detection of isogenies, and local constancy of finite flat rank.
