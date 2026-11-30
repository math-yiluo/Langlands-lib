# Weak constant-term vanishing from counting and Harish-Chandra theory

`AdelicTemperedWeakVanishingReductionStatement` reduces Delorme's Lemma
3.10(ii) to arithmetic Harish-Chandra finiteness, the finite parabolic
transfer of enveloping centers, and the sharp count of rational conjugates
on a Siegel chart. The first two imply parabolic Harish-Chandra finiteness
and hence finite normalized exponent decompositions. The center transfer
also gives center finiteness of height twists. The counting bound combines
with the local derivative estimate to give the sharp logarithmic Siegel
bounds for derivatives of weighted square-integrable forms.

Ordinary constant-term automorphy is supplied by `constantTermAutomorphy`,
which applies to the archimedean part of the given compact. It combines with
the normalized decomposition to give every weak term needed in the
vanishing induction.

The integrability step is conditional on lower vanishing. Fix a standard
index `J` and suppose that the zero function is the weak constant term of
the original form at every strictly smaller index. Under this hypothesis
the chamber decay estimate applies to each ordinary unitary-normalized
eigenvector in the split-component orbit span of the weak term at `J`, and
with the Levi comparison it gives square integrability on the norm-one
slice. This is the hypothesis of Delorme's Lemma 3.10(i). A zero-size
closed matrix embedding forces the ambient adelic group to be a
subsingleton, so in that case the slice has constant integrand and finite
mass.

For the inverse height twist, the standard preservation results give left
invariance, smoothness, compact finiteness and moderate growth. The center
finiteness premise supplies the last automorphy condition. The twisted
eigenvector then belongs to the square-integrable induced space by the
norm-one criterion. The eigenvector vanishing reduction uses the assumed
orthogonality on every split slice and strong induction on the number of
simple roots in the standard parabolic index. Its induction hypothesis is
the vanishing of the weak terms at all strictly smaller indices, which is
exactly the hypothesis of the integrability step. At the top index the weak
term is the original form, so the induction gives pointwise vanishing.

Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107, published PDF pp. 10–16, §3 and Lemma 3.10.
