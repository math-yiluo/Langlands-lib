# Automorphy of isobaric sums of cuspidal representations at every place

`Langlands.Global.cuspidalIsobaricAutomorphy` proves
`Langlands.Global.CuspidalIsobaricAutomorphyStatement.{u, uQ}`. The number field
has compact additive adele quotient. The input consists of cuspidal realizations
of ranks summing to `r + 1` and spectral presentations with irreducible admissible
finite components. The proof gives one irreducible automorphic operator subquotient
of `GL_(r+1)` with the prescribed finite isobaric sums and with the Langlands
quotients of the ordered concatenated parameters at the real and complex places.
[Statement](CuspidalIsobaricAutomorphyStatement.md)

## Eisenstein continuation

The finite restriction of enveloping centers gives arithmetic Harish-Chandra
finiteness and then finiteness on the parabolic quotients. It also gives center
finiteness of parameter twists, which completes the automorphy proof for those
twists. The proof of `cuspidalProjectionExistenceReduction` uses a reproducing
convolution and cuspidal vanishing to pass from the continuous cuspidal projection
to an automorphic one. `cuspidalProjectionDecompositionReduction` applies this to
automorphic constant terms, uses vanishing for uniqueness, and uses parabolic
finiteness to give a finite decomposition by split-component exponents.
[Twist automorphy](../AdelicParameterTwistAutomorphyReduction.md),
[projection existence](../AdelicCuspidalProjectionExistenceReduction.md),
[projection decomposition](../AdelicCuspidalProjectionDecompositionReduction.md)

Cuspidal exponent boundedness and ascent give the injectivity of leading
cuspidal components. With the uniform cuspidal expansion and the automorphy of
twists and convergent series, `eisensteinRegularUniqueness_of` compares the
leading components for sufficiently positive parameters.
`eisensteinCuspidalTestSystem_of` combines this uniqueness with standardization,
the exponent decompositions and the integrable majorants for Levi cusp forms.
It gives the constant-term equations tested against cusp forms on norm-one
Levi quotients, using polynomials in translation by one split-component point.
[Regular uniqueness](../AdelicEisensteinRegularUniquenessReduction.md),
[cuspidal test system](../AdelicEisensteinCuspidalTestSystemReduction.md)

`eisensteinMeromorphicContinuation_of_induced_of_cuspidalTests` takes this system
and `inducedHarishChandraEquations`. It transports the convolution equations
through the convergent Eisenstein sum and obtains local finite-dimensional bounds
for the space of solutions. The continuation principle gives meromorphic
solutions in uniform-growth Fréchet spaces. They glue by meromorphic uniqueness
and give automorphic values where the analytic system has a unique solution.
[Continuation from equations](../AdelicEisensteinContinuationFromEquations.md)

The analytic argument follows Bernstein–Lapid (2024). The norm-one pairing is
§6.2, (6.8), the leading-component result is Theorem 6.3, printed p. 203 (PDF p. 17),
and the expansion and uniqueness are Corollary 6.10 and (6.21)–(6.22),
§6.10, printed pp. 208–209 (PDF pp. 22–23). The system and its local finiteness
are in §§8.3–8.4, (8.2a–b), (8.3) and the proposition, printed pp. 223–224
(PDF pp. 37–38). The continuation principle is Theorem 3.3, printed p. 194
(PDF p. 8), with the Fréchet formulation at the end of §8.6, printed p. 226
(PDF p. 40). The registered journal PDF is
`bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`, SHA-256
`6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
[Bernstein–Lapid](https://doi.org/10.1090/jams/1020)

## Realizing the prescribed tensor

`cuspidalIsobaricAutomorphy_of_eisensteinContinuation` uses
`cuspidalIsobaricBlockSectionEmbedding` to embed the source induction tensor,
with the original block order, into smooth compact-finite scalar sections.
The finite local isobaric sums are subquotients of the local inductions and are
spherical outside a finite set. The real and complex standard modules for the
ordered concatenations give the archimedean irreducible quotients, which are
constituents of the corresponding original-order modules. The restricted tensor
of these local constituents is therefore a subquotient of the source tensor.
[Block section embedding](CuspidalIsobaricBlockSectionEmbedding.md),
[local data and tensor realization](CuspidalIsobaricTensorRealization.md)

The block section reduction specializes Eisenstein continuation on finite-dimensional
compact projection ranges. Convergence-region injectivity and specialization produce
a surjection from a stable space of automorphic forms onto the prescribed tensor,
compatible with the finite translations and archimedean compact and Lie operators.
The tensor realization gives a single irreducible operator subquotient. Inserting
nonzero vectors in the other tensor factors supplies the place embeddings.
At an infinite place, composing the standard-module quotient map with its place
embedding gives the required map with nonzero irreducible image.
[Block specialization](CuspidalIsobaricBlockSpecialization.md),
[tensor descent](CuspidalInducedTensorDescent.md)

This is the induced-constituent argument of Getz–Hahn (2024), Theorems 10.6.3–10.6.4,
10.7.1 and 10.7.5, printed pp. 285–286 and 288 (PDF pp. 297–298 and 300).
The compact realization uses §10.1, printed pp. 270–271 (PDF pp. 282–283).
The restricted tensor and specialization follow Langlands (1979),
*On the notion of an automorphic representation*, Lemma 1 and Proposition 2
with Lemmas 7–9, printed pp. 203–207 (Corvallis Part I PDF pp. 198–202).
The registered PDFs are `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`,
and `langlands-1979-notion-automorphic-representation`, SHA-256
`3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`.
