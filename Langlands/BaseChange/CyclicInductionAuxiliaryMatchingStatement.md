# An auxiliary matched pair for cyclic automorphic induction

`Langlands.BaseChange.CyclicInductionAuxiliaryMatchingStatement` gives the
local pair of Henniart–Herb, Theorem 7.9, for an unramified cyclic extension
\(E/F\) of \(p\)-adic fields of degree \(d\). Write \(G=\mathrm{GL}_{md}(F)\)
and \(H=\mathrm{GL}_m(E)\) for \(m>0\). Equality of the absolute ramification
indices of \(E\) and \(F\) expresses unramifiedness. At the place used in
Theorem 7.9, the completion algebra is a field and the degree of the local
extension is the global degree.

The character \(\kappa\) has kernel \(N_{E/F}(E^\times)\). In the unramified
case the norm subgroup contains \(\mathcal O_F^\times\), so this character is
unramified. The embedding `restrictionEmbedding b m` and the transfer factor
use an \(F\)-basis `b`, the Galois generator `σ₀`, and
`e₀` satisfying \(\sigma_0(e_0)=(-1)^{m(d-1)}e_0\) and \(e_0\ne0\).
The scalar group in both function spaces is \(F^\times\), embedded in
\(H\) through \(F^\times\to E^\times\). For any locally constant
unitary character \(\chi\) of \(F^\times\), the two character conventions
are \(\chi\) on \(H\) and \(\chi'=\chi\kappa^{md(d-1)/2}\) on \(G\),
as in Henniart–Herb, §7.6.

The test on each group belongs to the complex span of coefficients
\(g\mapsto \ell(\rho(g)w)\) of the actual irreducible supercuspidal
representations, with \(w\) a vector and \(\ell\) in the smooth dual.
The output tests are locally constant, are compactly supported modulo
the image of \(F^\times\) in their respective groups, and satisfy
\(f(zh)=\chi(z)^{-1}f(h)\) and \(\phi(zg)=\chi'(z)^{-1}\phi(g)\).
On \(G\), every nonzero value is at a regular elliptic element. On \(H\)
the condition is imposed after embedding in \(G\).
`AreKappaMatching` gives the weighted orbital identity on the
regular semisimple set of \(G\) intersected with \(H\), using one common
measure on the centralizer. The last conjunct supplies an elliptic
element and compatible measures with a nonzero ordinary orbital
integral there. At that element the matching identity gives a nonzero
weighted orbital integral as well, using the common centralizer in \(G\).

## Construction in the source

Henniart and Herb use an unramified extension \(E'/E\) of degree \(m\) and
identify its lattice with \(\mathcal O_E^m\) and \(\mathcal O_F^{md}\)
in integral bases. In A.1 they construct supercuspidal representations
by compact induction from characters of \(E'^\times\) times a principal
congruence subgroup. Its counterpart on \(H\) uses the restricted
character. Take the element \(\zeta\) in A.1 to be a lift of a primitive
generator of \(k_{E'}^\times\). For \(q=|k_F|\) and \(N=md\), the class
of its residue modulo \(k_F^\times\) has order \((q^N-1)/(q-1)\).
This exceeds \(q^j-1\) for \(0<j<N\). Thus any Frobenius power fixing
that scalar class fixes \(\bar\zeta\). The choice also gives distinct
conjugate residues and a minimal polynomial of degree \(N\). Put
\(J=E'^\times K_a\) and \(J_H=J\cap H\), with \(K_a\) the principal
congruence subgroup below.

The scalar character in A.1 is arranged as follows. Choose the integer
\(a\) deep enough that the finite group \(\mu_N(F)=\ker(z\mapsto z^N)\)
meets \(1+\varpi^a\mathcal O_{E'}\) only in \(1\).
The principal-unit character of A.1 and the restriction of \(\chi^{-1}\)
to \(\mu_N(F)\) then define a unitary character on their product. The
principal-unit character is trivial on \(1+\varpi^{2a}\mathcal O_{E'}\),
so the product character extends over the finite quotient of the integral
units by this subgroup. A character of a subgroup of a finite abelian
group extends by adjoining one generator at a time and choosing the
required root of its value on the first power lying in the subgroup.
Assign any unitary value on \(\varpi\) to obtain the inducing character
on \(E'^\times\). Extend it to \(J\) as in A.1 and denote it by \(\theta\).
Thus \(\theta|_{\mu_N(F)}=\chi^{-1}|_{\mu_N(F)}\).

The smooth character \(\delta=\chi^{-1}/(\theta|_{F^\times})\) descends to
\((F^\times)^N\) by \(z^N\mapsto\delta(z)\). This character is smooth.
Indeed, for \(s=\operatorname{ord}_F(N)\), Hensel's lemma at \(1\) for
\(X^N-y\) shows that the image of \(1+\varpi^b\mathcal O_F\) under the
power map contains \(1+\varpi^{b+2s+1}\mathcal O_F\). Take \(b\) so that
\(\delta\) is trivial on the former subgroup. The subgroup
\((F^\times)^N\) has finite index in \(F^\times\), since its valuations
are \(N\mathbf Z\) and it contains a deep open subgroup of the compact
integral units. The same extension by roots gives a smooth unitary
character \(\lambda\) on \(F^\times\) with \(\lambda(z^N)=\delta(z)\).

Replace \(\theta\) on \(J\) by \(\widetilde\theta=\theta(\lambda\circ\det_G)\)
and use its restriction to \(J_H\). These are the inducing characters
of the determinant twists of the original compact inductions. On \(H\)
the twist is by \(\lambda\circ N_{E/F}\circ\det_H\), since restriction of
scalars gives \(\det_G(\iota h)=N_{E/F}(\det_H h)\).
Indeed, after extending scalars to a splitting field for \(E/F\), the
restricted action decomposes into the actions under the embeddings of \(E\).
The product of their determinants is the norm.
The same factor therefore multiplies the two orbital integrals at each
matching element, and it is invariant on the Galois orbit in \(H\).
The corrected coefficients have scalar character \(\chi^{-1}\).
For example, for the unramified quadratic extension of \(\mathbf Q_2\)
and \(m=1\), one may take \(a\ge 2\) and prescribe the value of \(\theta\)
at \(-1\). The correcting character then cancels the prescribed
principal-unit values on every scalar, including
\(1+2^{2a-1}\).

In A.2 write \(S=\zeta\mathcal O_F^\times K_a\), where
\(K_a=1+\varpi^a\operatorname{End}_{\mathcal O_F}(\mathcal O_{E'})\).
Every element of \(S\) has irreducible separable characteristic polynomial
modulo \(\varpi\) and generates an unramified field of degree \(N\) over \(F\).

A \(G\)-class meeting \(S\) and \(H\) meets \(S\cap H\) after Galois
conjugation and \(H\)-conjugation by A.4. For \(\gamma\in S\cap H\),
suppose \(g\gamma g^{-1}\in S\). Carayol's Proposition 3.4 puts \(g\)
in the scalar times integral group. After removing the scalar, reduction
shows that \(\bar g\) conjugates multiplication by \(\bar\zeta\) to a scalar
multiple of itself. Conjugate multiplication operators give Frobenius
conjugate residues. The choice of \(\zeta\) forces \(\bar g\) to centralize
\(\bar\zeta\), so \(\bar g\) is multiplication by an element of
\(k_{E'}^\times\). After removing a lift of that unit, use the
congruence-level argument of A.5. If \(g=1+\varpi^b X\) with \(b<a\),
the leading commutator of \(X\) with multiplication by \(\zeta\) belongs
to the multiplication algebra over the residue field. It pairs to zero
with that entire algebra under the trace, by cyclicity. The trace
pairing on \(k_{E'}\) is nondegenerate, so the commutator is zero and
\(\bar X\) is itself a multiplication operator. Removing a lift of
\(1+\varpi^b\bar X\) raises the congruence level. This proves
\(g\in J\).

Use the upper function on \(H\) obtained by summing the coefficients
at \(\sigma h\) **with the cutoff \(\sigma h\in S\cap H\) on each
summand**, as in the orthogonality calculation of A.3, printed p. 189.
The displayed formula of A.2, printed p. 186, places the union cutoff
on the whole sum. The termwise cutoff gives the right integrals.
In fact, for \(\gamma\in S\cap H\), a nonzero summand along the
\(H\)-orbit of \(\gamma\) gives a conjugator into \(S\) in the coset of
an \(F\)-linear lift of \(\sigma\) in the normalizer of \(H\).
It belongs to \(J\) by the preceding argument. Since \(J\) acts
trivially on the embedded scalars \(E\) for such a normalizing
conjugator, only \(\sigma=1\) can contribute. Indeed the lift has
residue action on the scalar field of \(H\), whereas an integral
element of \(J\) reduces to multiplication by a unit of \(k_{E'}\).
The scalar field is unramified, so its Galois action is faithful on
the residue field.

The initial test on \(G\) is the corrected inducing coefficient restricted to
\(S\), divided by the volume of the integral part of \(J\). Use the
corresponding volume denominator for the sum on \(H\).
The integrals at \(\gamma\) then use exactly \(J\) on \(G\) and
\(J\cap H\) on \(H\), modulo the common centralizer. Both groups
preserve the corresponding supports. The determinant weight is trivial
on \(J\), by the norm on \(E'^\times\) and integrality on \(K_a\).
The inverse volumes of the integral parts of the two inducing groups
cancel their quotient volumes against the common centralizer measure.
The resulting orbital integrals are the same nonzero inducing
character value divided by the measure of the integral part of the
centralizer. The transfer factor is one there for unit \(e_0\),
since the distinct unit residues give unit discriminants and resultants.
Galois invariance of the sum on \(H\) and the covariance of the weighted
integral times the transfer factor extend the equality to every regular
class that meets the support. Both sides vanish on the other classes.

Section A.3 averages along the common scalar subgroup using §7.6, with
\(\chi'\) on \(G\) and \(\chi\) on \(H\). The change of transfer factor
under scalar multiplication by \(z\) is
\(\Delta(z\gamma)=\kappa(z)^{md(d-1)/2}\Delta(\gamma)\).
The Weyl discriminants are invariant under central multiplication.
The resultant product contributes \(z^{m^2d(d-1)/2}\), and the difference
of the two integer exponents is a multiple of \(d\).
Thus the averages still match. At \(\gamma\in S\cap H\), the nonzero
terms in the ordinary orbital integral of the average use scalar units
only. They preserve \(S\), and \(\widetilde\theta(z)=\chi(z)^{-1}\)
for all scalar units. The average multiplies the ordinary orbital
integral by the positive volume of \(\mathcal O_F^\times\).

For the coefficient expansion, write an inducing-group element as
\(\varpi^j u k\), with \(u\in\mathcal O_{E'}^\times\) and \(k\in K_a\).
The scalar average of the cutoff requires the class of \(u\) to equal
that of \(\zeta\) in
\(\mathcal O_{E'}^\times/(\mathcal O_F^\times(1+\varpi^a\mathcal O_{E'}))\).
On \(G\), the scalar of valuation \(-j\) in the average contributes the
extra factor \((\chi'/\chi)(\varpi)^{-j}\) against
\(\widetilde\theta\). This is the unramified character of \(J\) sending
\(\varpi\) to \((\chi'/\chi)(\varpi)^{-1}\) and trivial on the integral
part of \(J\). Extend it to a determinant character of \(G\) by choosing
an \(N\)-th root of that value for the character of \(F^\times\) at
\(\varpi\). On \(H\), the scalar average uses \(\chi\) and gives no such
factor. The calculation on \(H\) applies to each summand before taking
the Galois sum.

Character orthogonality expresses the finite coset indicator as
\(|X|^{-1}\sum_{\xi\in X}\xi(\zeta)^{-1}\xi(u)\), where \(X\) is the
character group of that quotient. Extending each \(\xi\) trivially on
\(\varpi\) and the principal congruence subgroup varies the inducing
characters of A.1 while preserving their principal-unit restriction.
The determinant twists already applied and the unramified adjustment
on \(G\) preserve supercuspidality. Each resulting term is the inducing
coefficient of the corresponding compact induction, with the
coefficient extended by zero off its inducing group. The terms on \(H\)
also use their Galois conjugates. The functional giving the inducing
coefficient is evaluation at the identity on the compact induction.
The kernel of the inducing character inside the open inducing group fixes
this functional in the dual action, so it is smooth. The compact induction
carriers can be realized in the coefficient universes of the statement,
since their vectors are finitely supported modulo the open inducing
subgroups in these second-countable groups.

Changing the basis conjugates the embedding in \(G\). Conjugating the
test on \(G\) by the same change of basis preserves its conditions,
including the weighted integrals since \(\kappa\circ\det\) is
conjugation invariant. Changing a unit choice of \(e_0\) to another
allowed choice multiplies the transfer factor by the nonzero scalar
\(\kappa(a)\), where \(a\in F^\times\) is the ratio of the two choices,
and is accommodated by multiplying the function on \(H\) by that
scalar. The Haar measures of A.1 give mass one to the two maximal
compact subgroups. For measures rescaled on \(G\) and \(H\),
divide each test by its respective measure scale. The compatible
quotient measures scale by the same factors with the common
centralizer measure held fixed, preserving matching and nonvanishing.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
  Sections 7.1 and 7.3, printed pp. 161–163, specify the local test spaces.
  Section 7.6, printed pp. 166–167, gives central averaging.
  Theorem 7.9, printed p. 172, is proved in A.1–A.5, printed pp. 185–189.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
- H. Carayol, *Représentations cuspidales du groupe linéaire*,
  Ann. Sci. École Norm. Sup. (4) 17 (1984), 191–225.
  `carayol-1984-representations-cuspidales-groupe-lineaire`, SHA-256
  `5fa5cba427059d779832ec717944c6bdd1967996300d93956b770373dce7609e`.
  Proposition 3.4, printed p. 201, is the conjugacy result used in A.5.
  [Article](https://www.numdam.org/item/ASENS_1984_4_17_2_191_0/)
