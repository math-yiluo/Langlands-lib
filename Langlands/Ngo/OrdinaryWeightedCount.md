# Ordinary comparison by a full weighted count

`Langlands.Ngo.OrdinaryWeightedCountStatement` is a local reduction of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Theorem 1.11.1.
It uses the volume conventions of Propositions 8.2.5 and 8.2.7 and the
common group in the calculation of §§8.5.6–8.5.8 and 8.6.7–8.6.8.
The ambient side carries the character and the endoscopic side carries
the power of the residue cardinality, as in Lemma 8.5.7 and the final
orbital integral equality on p. 163.

Assume `Local.GeometricArcCentreStatement`. For each ordinary pair the
statement chooses a single fixed dual parameter valid for all comparisons
of the two separable closures. For one geometric Frobenius it gives the
two full section models and their relative identity components, the two
coset fibres and full Picard actions with positive real parts of their
stable counts, and normalized Kottwitz coordinates on the ambient side.
The parameter passes the integral Kottwitz test. Its inverse on loops
kills the full integral subgroup and determines a unique character
$\chi$ of the full ambient twist coinvariants.

Use the given matching torus isomorphism to regard the two **neutral**
integral point groups $S$ and $T$ as subgroups of the ambient rational
torus. Their intersection is open. For every open subgroup $Z$ contained
in both, the indices are positive and finite and `P.Comparison` is
equivalent to

$$
[T:Z]\,U.\mathrm{weighted}(\chi)
 = (\#k)^{r}\,[S:Z]\,V.\mathrm{stable}.
$$

Here $U,V$ use the **full** Picard groups and $r$ is `P.exponent`.
The factors appear on opposite sides because the counts include the
respective neutral volumes. Each count divided by the corresponding
index is normalized by the same volume of $Z$.

The statement allows the intersection itself as $Z$. It neither
identifies $Z$ with the sections of a global model nor establishes the
count equality by stabilization.
