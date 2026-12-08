# Length two from a detecting uniform Jacquet module

Module `Langlands.Covering.KazhdanPatterson.KPUniformJacquetLengthTwo`.

`KPCuspidalInductionSubquotient` says that a representation of a
standard covered Levi is a subquotient of normalized induction of a
cuspidal representation from a smaller standard covered Levi. When the
inducing block sizes are all equal, `uniformJacquet_nontrivial` shows
that Jacquet restriction to that uniform Levi detects every nonzero
subquotient.

The length comparison applies to a finite-length representation with
an irreducible socle and an irreducible head. Assume its uniform Jacquet
module has finite length strictly exceeding that of the head, and at
most the sum of those of the head and socle. The strict inequality
makes the kernel of the quotient map nonzero. The irreducible socle
embeds in that kernel because the kernel has finite length. Additivity
of Jacquet lengths forces the quotient of the kernel by that embedded
socle to have zero Jacquet module. Detection then makes the quotient
zero, so the original representation has length two.

The calculation is the numerical form of the Jacquet inequality in
Lapid and Mínguez, Appendix A, Lemma A.9, equation (A.3). The covered
application uses the exact normalized Jacquet functor and cuspidal
support in Kaplan, Lapid and Zou, §5.2 and §5.4.
[Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
