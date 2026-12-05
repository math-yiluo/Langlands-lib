# Three inputs for the tempered cohomology vanishing of the Harris similitude group

The module `Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingInputs` states
three propositions about the real points \(G=GG(\mathbb R)\) of the Harris
similitude group, in the vocabulary of `Langlands.Shimura.PEL.HarrisKottwitzRealTests`.
The file states them and does not prove them. Together they imply
`HarrisTemperedCohomologyVanishingStatement` of
`Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`; the implication is proved in
`Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingReduction`.

All three take central simple unitary data `D` and Harris signature charts `C`; the
last two also take an algebraic coefficient `ρ`, finite dimensional over its field
of definition \(L\), whose extension to \(\mathbb C\) is the coefficient system
\(\xi\). As in `HarrisKottwitzRealTests`:

- a representation is a Hilbert realization `RealRepresentation D C`: a topologically
  irreducible, `K_∞`-admissible continuous representation \(\pi\) of \(G\) on a
  Hilbert space, with the differentiated action `P.lie` of
  \(\mathfrak g=\)`D.complexLieAlgebra` on the subspace of `K_∞`-finite vectors and
  the action `P.compactAction` of \(K_\infty=\)`D.archimedeanCentralizer C`, the
  centralizer of the Harris homomorphism \(h\), on the same subspace;
- `relativeCohomology D C ρ P i` is the relative Lie algebra cohomology
  \(H^i(\mathfrak g,K_\infty;\pi_{K_\infty}\otimes\xi)\);
- `HasDualInfinitesimalCharacter D C ρ P` says that every element of the centre
  \(Z(\mathfrak g)\) of \(U(\mathfrak g)\) acts on \(\pi_{K_\infty}\) by the scalar by
  which it acts on the contragredient \(\xi^\vee\);
- `IsTempered μ` and `IsDiscreteSeries μ` are unitarity on the norm-one slice
  \(G_1\) (`normOne`) together with matrix coefficients of `K_∞`-finite vectors in
  \(L^{p}(G_1,\mu)\) for every \(p>2\), respectively in \(L^2(G_1,\mu)\).

`HasInfinitesimalCharacter P.lie` is the predicate of
`Langlands.Representation.Archimedean.RealGenericLargeReduction`: every element
\(z\) of the centre \(Z(\mathfrak g)\) of \(U(\mathfrak g)\) acts on the
`K_∞`-finite vectors of `P` by a scalar \(c\in\mathbb C\) depending on \(z\).
A character of the centre is a homomorphism from the centre `Subgroup.center G` of
\(G\) to \(\mathbb C^\times\), and `HasCentralCharacter` says that the centre acts
through it by scalars.

## Infinitesimal character of the finite part

`HarrisFinitePartInfinitesimalCharacterStatement D C`: for every character \(\chi\)
of the centre of \(G\) and every representation `P` with central character \(\chi\),
`HasInfinitesimalCharacter P.lie` holds.

Borel and Wallach, 0.2.5 (printed p. 4, PDF p. 23), note that an irreducible
admissible `(𝔤, K)`-module has an infinitesimal character, with \(K\) a maximal
compact subgroup. That remark does not apply directly here, because the
`(𝔤, K_∞)`-module of `K_∞`-finite vectors of `P` need not be irreducible. Take
\(E=\mathbb Q\), \(F=\mathbb Q(i)\), \(A=M_2(F)\) with the involution
\(x\mapsto Jx^*J\), \(J=\mathrm{diag}(1,-1)\), so that \(G=GU(1,1)\). Every element
of \(K_\infty\) has positive multiplier, while the coordinate swap has multiplier
\(-1\). The sum of a holomorphic and an antiholomorphic discrete series, which the
swap interchanges, is irreducible for \(G\), but its `K_∞`-finite part is the direct
sum of two `(𝔤, K_∞)`-submodules. The statement is therefore derived from
topological irreducibility as follows.

- The complex group of the similitude group is connected, so \(\mathrm{Ad}(G)\)
  consists of inner automorphisms of \(\mathfrak g\) (\(G\) is of connected type in
  the sense of Borel–Wallach 0.3.1, printed p. 5, PDF p. 24). Inner automorphisms fix
  \(Z(\mathfrak g)\) elementwise, so on the smooth vectors \(V^\infty\) of \(\pi\)
  every \(z\in Z(\mathfrak g)\) commutes with \(\pi(g)\) for all \(g\in G\), including
  the elements of negative multiplier.
- The `K_∞`-finite vectors are smooth. Since the split part of the centre lies in
  \(K_\infty\) and acts by the scalars of \(\chi\), the `K_∞`-isotypic subspaces are
  the isotypic subspaces of a compact subgroup; by admissibility they are finite
  dimensional, and they are preserved by \(z\), which commutes with \(K_\infty\).
  Choose an eigenvalue \(c\) of \(z\) on a nonzero isotypic subspace.
- The kernel of \(z-c\) on \(V^\infty\) is nonzero and \(G\)-invariant, so its
  closure in the Hilbert space is \(G\)-invariant and, by topological
  irreducibility, everything. The projection onto an isotypic subspace is continuous
  and commutes with \(z\), so it maps this kernel onto a dense, hence (finite
  dimension) equal, subspace of that isotypic subspace. Thus \(z\) acts by \(c\) on
  every `K_∞`-finite vector.

## Splitting off the positive scalars

The cited theorems of Borel and Wallach concern a group with a maximal compact
subgroup \(K\). Here \(K_\infty\) is not compact: it contains the positive real
scalars. The last two statements are therefore derived through the multiplier-one
group, using the following notation and facts.

- \(A_G^+\) is the group of positive real scalars \(r\cdot 1\) (multiplier \(r^2\)),
  with Lie generator \(Z\). It is central in \(G\).
- \(H=G_1\cap G^+\) is the group of elements of multiplier \(1\), where \(G^+\) is
  the open normal subgroup of elements of positive multiplier, of index at most
  \(2\). The group \(H\) is the group of real points of the unitary group, a product
  of unitary groups \(U(p,q)\) over the real places. It is connected with compact
  centre, and its complexified Lie algebra is written \(\mathfrak h\).
- \(G=A_G^+\times G_1\), \(G^+=A_G^+\times H\) and \(\mathfrak g=\mathbb C Z\oplus
  \mathfrak h\). Every element of \(K_\infty\) has positive multiplier, and
  \(K_\infty=A_G^+\times K_c\) with \(K_c=K_\infty\cap H\), a maximal compact
  subgroup of \(H\). The diagonal compact torus lies in \(K_c\) and is a maximal torus
  of \(H\), so \(\operatorname{rk}H=\operatorname{rk}K_c\).
- If \(\xi\) has central character \(\chi\) and \(\pi\) has central character
  \(\chi^{-1}\), then \(A_G^+\) acts trivially on \(\pi_{K_\infty}\otimes\xi\) and
  \(Z\) acts by \(0\). Restriction along the inclusion of the multiplier-one pair
  \((\mathfrak h,K_c)\) then identifies, in every degree, `relativeCohomology D C ρ P
  i` with the relative Lie algebra cohomology
  \(H^i(\mathfrak h,K_c;\pi_{K_\infty}\otimes\xi)\) of the restrictions. The
  argument works on relative cochains. The projection \(\mathfrak g\to\mathfrak h\)
  along \(\mathbb C Z\) is a left inverse of the inclusion. It changes each Lie
  element by a multiple of \(Z\), which lies in the Lie algebra of \(K_\infty\), so
  it identifies the two quotients by the stabilizer Lie algebras. Because \(A_G^+\)
  acts trivially, \(K_\infty\)-equivariance of a cochain is \(K_c\)-equivariance.
  The inclusion and projection preserve brackets and the coefficient actions, so the
  differentials agree.
- This is the general construction `cohomologyEquivOfSplitProjection` of
  `Langlands.Representation.Archimedean.RelativeCohomologyRestriction`, which has
  no universe restriction. Its published specialization to the Harris similitude
  group is `actualUnitaryRelativeCohomologyEquiv` (module
  `Langlands.Shimura.Unitary.SimilitudeNormOneRelativeCohomology`). That
  specialization is stated for data `D` whose base types \(E\), \(F\), \(A\) lie in
  the lowest universe. The statements here have arbitrary base universes, and for
  them the same split-projection argument gives the comparison.
- Since \(A_G^+\) acts on \(\pi\) by scalars, the `K_∞`-finite vectors of \(\pi\)
  are its \(K_c\)-finite vectors.

## Wigner's lemma for the whole centre

`HarrisCohomologyInfinitesimalCharacterStatement D C ρ`: let \(\xi\) be irreducible
(`IsIrreducibleCoefficient D ρ`) with central character \(\chi\), and let `P` have
central character \(\chi^{-1}\) and satisfy `HasInfinitesimalCharacter P.lie`. If
`relativeCohomology D C ρ P i` is nonzero for some \(i\), then
`HasDualInfinitesimalCharacter D C ρ P` holds.

Borel and Wallach, I.5.3(ii) (printed p. 17, PDF p. 36): for `(𝔤, K)`-modules
\(U\) finite dimensional and \(V\) with infinitesimal characters \(\chi_U\), \(\chi_V\),
if \(\chi_{U^*}\neq\chi_V\) then \(H^q(\mathfrak g,K;U\otimes V)=0\) for all \(q\).
The theorem is applied to the pair \((\mathfrak h,K_c)\) of the previous section,
in which \(K_c\) is compact.

- By the comparison of the previous section, the cohomology
  \(H^i(\mathfrak h,K_c;\pi_{K_\infty}\otimes\xi)\) is nonzero.
- \(V=\pi_{K_\infty}\) has an infinitesimal character for the centre
  \(Z(\mathfrak h)\) of \(U(\mathfrak h)\), which lies in \(Z(\mathfrak g)\). The
  infinitesimal character of `P.lie` on \(Z(\mathfrak g)\) is a hypothesis.
- \(U=\xi\) has an infinitesimal character for \(Z(\mathfrak h)\), even where its
  restriction to \(H\) is reducible. Indeed every \(z\in Z(\mathfrak g)\) acts on
  \(\xi\) by a scalar, by Schur's lemma: \(\xi\) is irreducible for \(G\), and \(z\)
  commutes with \(\xi(G)\) because \(\mathrm{Ad}(G)\) fixes \(Z(\mathfrak g)\).
- The contrapositive of I.5.3(ii) then says that \(Z(\mathfrak h)\) acts on
  \(\pi_{K_\infty}\) by the same scalars as on \(\xi^\vee\).
- On the remaining generator \(Z\), \(\pi\) acts by the derivative of
  \(\chi^{-1}\) on \(A_G^+\), and so does \(\xi^\vee\), whose central character is
  \(\chi^{-1}\). Since \(\mathfrak g=\mathbb C Z\oplus\mathfrak h\) is a direct sum
  of ideals, \(U(\mathfrak g)=\mathbb C[Z]\otimes U(\mathfrak h)\) and
  \(Z(\mathfrak g)=\mathbb C[Z]\otimes Z(\mathfrak h)\). So the scalars agree on all
  of \(Z(\mathfrak g)\), which is `HasDualInfinitesimalCharacter D C ρ P`.

The statement concerns every element of \(Z(\mathfrak g)\), not only the Casimir
element.

## Tempered representations with cohomology

`HarrisTemperedCohomologicalDiscreteSeriesStatement D C ρ`: let \(\xi\) be
irreducible with central character \(\chi\), let \(\mu\) be a Haar measure on
\(G_1\), and let `P` be tempered (`P.IsTempered μ`) with central character
\(\chi^{-1}\) and the infinitesimal character of \(\xi^\vee\). If
`relativeCohomology D C ρ P i` is nonzero for some \(i\), then `P` is essentially
discrete series (`P.IsDiscreteSeries μ`). No irreducibility of the `K_∞`-finite part
is assumed.

Borel and Wallach, III.5.2(iii) (printed p. 69, PDF p. 88): if \(V\) is an
irreducible tempered `(𝔤, K)`-module that is not a fundamental series
representation, then \(H^*(\mathfrak g,K;V\otimes F_\lambda)=0\); this follows from
Theorem III.5.1 on the same page, which shows that nonzero cohomology of a
representation \(I_{P,\sigma,\nu}\) induced from a discrete series \(\sigma\) of
\({}^0M\) forces \(\nu=0\) and \(P\) fundamental. By III.4.1 (printed p. 66, PDF
p. 85), a reductive group of connected type whose rank equals the rank of a maximal
compact subgroup is its own fundamental parabolic subgroup. Section III.1.1 (printed
p. 59, PDF p. 78) fixes the setting of these results: a connected reductive group
and a maximal compact subgroup. Temperedness is the bound of IV.3.6 (printed p. 83,
PDF p. 102): \(|\langle\pi(g)v,w\rangle|\le C\,\Xi(g)\) for `K`-finite \(v,w\).

These results are applied to the connected group \(H\) of the section on the positive
scalars, with its maximal compact subgroup \(K_c\), and not to \(G\) or \(G^+\). The
group \(G^+\) still contains the split factor \(A_G^+\), on which \(\pi\) need not
be unitary. The `K_∞`-finite part of `P` may be reducible (see the example above),
and the steps are these.

- *Restriction to \(H\).* By `IsTempered`, \(\pi\) is unitary on \(G_1\). It is
  topologically irreducible there, because \(G=A_G^+\times G_1\) and \(A_G^+\) acts
  by scalars. The group \(H\) is open and normal in \(G_1\) of index at most \(2\).
  So by Borel–Wallach II.5.5 and its proof (printed p. 42, PDF p. 61), \(\pi\)
  restricted to \(H\) is an orthogonal direct sum of finitely many irreducible
  unitary admissible representations \(\pi_j\), each isomorphic to a
  \(G_1\)-conjugate of one of them. Orthogonality is possible because \(\pi\) is
  unitary on \(G_1\), so the orthogonal complement of an invariant subspace is
  invariant. Their \(K_c\)-finite parts \((\pi_j)_{K_c}\) are irreducible
  \((\mathfrak h,K_c)\)-modules, by the fact used in the proof of II.5.6. Their direct
  sum is \(\pi_{K_\infty}\).
- *Cohomology.* The rational representation \(\xi\) restricted to \(H\) is a finite
  direct sum of irreducible representations \(\xi_k\), as in the proof of III.5.3
  (printed pp. 69–70). By the comparison with the norm-one pair, some
  \(H^*(\mathfrak h,K_c;(\pi_j)_{K_c}\otimes\xi_k)\) is nonzero.
- *Temperedness on \(H\).* The \(K_c\)-finite matrix coefficients of \(\pi_j\) are
  matrix coefficients of `K_∞`-finite vectors of \(\pi\) restricted to \(H\). The
  restriction of \(\mu\) to the open subgroup \(H\) is a Haar measure of \(H\). So
  these coefficients lie in \(L^p(H)\) for every \(p>2\). Knapp, Theorem 8.53
  (printed p. 260, PDF p. 274), shows that for an irreducible admissible
  representation, `K`-finite matrix coefficients in \(L^{2+\varepsilon}\) for every
  \(\varepsilon>0\) are dominated by multiples of the spherical function
  \(\Xi=\varphi_0\). That is the temperedness of IV.3.6 and Knapp VII.§11 (printed
  p. 198, PDF p. 212). Knapp works with linear connected semisimple groups. One
  passes from \(H\) to its derived group, a product of special unitary groups,
  because \(H\) is the product of its compact centre and its derived group, and the
  centre acts in \(\pi_j\) by a unitary character, which does not change absolute
  values of matrix coefficients.
- *Discrete series.* III.5.2(iii) for \(H\) makes \(\pi_j\) a fundamental series
  representation. Since \(\operatorname{rk}H=\operatorname{rk}K_c\), III.4.1 makes
  \(H\) its own fundamental parabolic subgroup, so \(\pi_j\) is a discrete series
  representation of \(H\). As \(H\) has compact centre, its matrix coefficients are
  then square integrable on \(H\): in the sense of 0.2.8 (printed p. 4, PDF p. 23)
  this holds for all matrix coefficients, modulo the compact centre. The other
  constituents are \(G_1\)-conjugates of \(\pi_j\) and hence also discrete series.
- *Square integrability on \(G_1\).* On \(H\) a matrix coefficient of \(\pi\) is the
  sum of matrix coefficients of the orthogonal constituents, so it is square
  integrable. On the other coset \(sH\), when it exists,
  \(\langle\pi(sx)v,w\rangle=\langle\pi(x)v,\pi(s)^{-1}w\rangle\) is a matrix
  coefficient of \(\pi\) restricted to \(H\), and translation by \(s\) preserves
  \(\mu\). So the `K_∞`-finite matrix coefficients of \(\pi\) lie in
  \(L^2(G_1,\mu)\). Together with the unitarity on \(G_1\), this is
  `P.IsDiscreteSeries μ`.

The central-character hypotheses are used in the comparison with the norm-one pair.
The infinitesimal character hypothesis restricts the statement to the case in which
it is used and is not needed by the cited theorems.

## Sources

- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed., AMS 2000,
  `borel-wallach-2000-continuous-cohomology-2nd-ed`. Chapter 0, 2.5 and 2.8, printed
  p. 4 (PDF p. 23), and 3.1, printed p. 5 (PDF p. 24); Theorem I.5.3, printed p. 17
  (PDF p. 36); Lemmas II.5.5 and II.5.6, printed p. 42 (PDF p. 61); III.4.1,
  printed p. 66 (PDF p. 85); III.1.1, printed p. 59 (PDF p. 78); Theorem III.5.1,
  Corollary III.5.2 and the proof of Proposition III.5.3, printed pp. 69–70 (PDF
  pp. 88–89); IV.3.6, printed p. 83 (PDF p. 102).
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
  Examples*, Princeton Mathematical Series 36, Princeton University Press, 1986,
  `knapp-1986-representation-theory-semisimple-groups`. Chapter VII §11, printed
  p. 198 (PDF p. 212); Theorem 8.53, printed p. 260 (PDF p. 274).
