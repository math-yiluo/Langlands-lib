# Detection of Hecke characters at degree-one places

For a number field $K$, let $C_K=\mathbb A_K^\times/K^\times$ with its
quotient topology. Suppose a continuous homomorphism
$\chi:C_K\to\mathbb C^\times$ is trivial on the image of $K_v^\times$
for every finite place of prime absolute norm outside a finite exceptional
set. Then $\chi=1$. There is no unitarity condition. The prime norm test
means that the residue field has degree one over its prime field.

This is an auxiliary statement for Arthur, *A stable trace formula III*,
§8, proof of Lemma 8.1, pp. 120–121, following (8.5)–(8.6), and the use of
restriction in the proof of Lemma 8.2, p. 127. Arthur uses density for the
idèle class group to detect a character by restrictions at places over
completely split places. In a Galois extension, a place of absolute residue
degree one lies over a completely split place if the place below is
unramified. Thus a test on all places over such split places gives the
hypothesis here after discarding the finitely many exceptions. The same
argument works above an intermediate Galois extension by multiplicativity
of residue degrees.

The formulation isolates the scalar character assertion. It does not
include the passage from Weil cohomology to characters or the choice of a
global torus. An elementary approach uses `PrimitiveTranslateStatement`
to vary principal idèles with controlled prime divisors, then weak
approximation to separate the local factors over a single rational prime.
