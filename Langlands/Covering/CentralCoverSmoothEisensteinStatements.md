# Eisenstein series of smooth finite-level sections on finite central coverings

`CoverSmoothEisensteinTheoremStatement` formulates the smooth finite-level versions
of Bernstein–Lapid, Theorem 2.3 (1), (3), (4) and (6), over a number field.
`CoverSmoothEisensteinSeriesStatement` concerns a single parabolic and
`CoverSmoothIntertwiningStatement` concerns two associated parabolics. Both use
the sum, integral, measure normalization and Iwasawa heights of
`CentralCoverEisensteinSeries`.

## Sections and inducing data

Let \(\pi:E\to G(\mathbb A_F)\) be a finite central covering with a rational
lift \(\sigma\), and let \(j_U\) lift the adelic points of the unipotent radical
of \(P=MU\). The left invariance subgroup for a section at \(P\) is
\(j_U(U(\mathbb A_F))\,\sigma(M(F))\), formed as `parabolicCoverSubgroup`.
The covered quotient for the Eisenstein values uses \(\sigma(G(F))\).
`IsCoverSmoothAutomorphicFunctionOn` requires left invariance, continuity,
plot-smooth archimedean slices, some right finite level, finiteness for the
archimedean enveloping center, and moderate growth measured through \(\pi\).
All smooth sections satisfying these conditions are allowed. The covering and
lifts use Mœglin–Waldspurger I.1.1 and I.1.3. For the identity projection, the subgroup
lifts are the subtype inclusions. `parabolicCoverSubgroup_subtype`,
`eisensteinSeries_id`, and `intertwiningOperator_id` identify the quotients and
operations with their linear versions.

The statements use the following spaces.

- `coverSmoothSectionsAtLevel` fixes a right finite-level subgroup \(L\) inside
  the inverse image of the Iwasawa compact and a finite-codimensional ideal
  \(J\) of the ambient archimedean enveloping center. The ideal must kill every
  archimedean slice at the identity. Every smooth section belongs to such a
  space by its center-finiteness and by shrinking its level into the finite part
  of the Iwasawa compact. The use of a common \(J\) and a common level comes
  from the fixed center and compact data in Bernstein–Lapid §7 and §8.2–§8.5.
  At fixed finite level the compact realization retains the smooth
  archimedean directions of the inducing space.
- In the split torus Levi case, `coverSmoothTorusSections` fixes a maximal
  abelian subgroup \(H\) of the torus preimage and a continuous character
  \(\chi\) on \(H\). The subgroup contains the rational Levi lift and the
  covering kernel. The character is trivial on the former and faithful on the
  latter. In addition to smooth automorphy, sections satisfy
  \[
    \varphi(hg)=\chi(h)\,\delta_P(\pi h)^{1/2}\,\varphi(g)
    \qquad(h\in H),
  \]
  where Lean uses the Iwasawa height at `halfModulusParameter` for the
  half-modulus. Each section has some finite level. The space therefore contains
  sections of every finite level for the same normalized torus character, as in
  Kazhdan–Patterson §II.1, pp.107–109.

For \(Q=M'V\) associated to \(P\), the fixed level and center ideal are the
same on both sides. The compact action commutes with the Iwasawa twists and
the untwisted intertwining operation. For the center, the normalized
restriction to the Levi is made using \(\delta_P^{-1/2}\) or
\(\delta_Q^{-1/2}\). The same ambient central element acts there through the
Harish-Chandra transfers identified by conjugation of the Levis. This is the
center comparison expressed by `LeviRestrictionCenterTransferStatement`
and used in Bernstein–Lapid §8.2. In the torus case \(H'\) and \(\chi'\) are
transported by \(x=\sigma(w)\), so that
\(\chi'(xhx^{-1})=\chi(h)\). The target transformation law uses
\(\delta_Q^{1/2}\).

## Continuation and singularities

`IsCoverMeromorphicContinuationOn` specifies scalar meromorphy in linear
coordinates at every point of the covering, with domain of holomorphy \(D\),
and agreement with the defining operation where the real parameter is
sufficiently regular. `IsMeromorphicInCoordinatesOn` includes
finite-dimensionality and requires the inverse image of \(D\) to be open and
dense in each coordinate system. The chamber threshold in the agreement may
depend on the section.

- **(1)** `CoverSmoothEisensteinMeromorphicContinuationFor` gives a family of
  continuations and a common \(D\) for the inducing space. Its values on \(D\)
  are smooth automorphic functions. In a neighborhood \(W\) of each coordinate
  point, each section has a continuation in a `UniformGrowthFrechetSpace` with
  one finite level and one growth exponent controlling all derivatives. Its
  regular domain in \(W\) is the inverse image of \(D\) in \(W\). This is the
  local Fréchet formulation of the corollary of Bernstein–Lapid §8.6.
- **(3)** `CoverSmoothIntertwiningMeromorphicContinuationFor` gives a family
  with one \(D\) for the source inducing space and values in the conjugate
  inducing space on \(D\). Meromorphy is tested by evaluation on the covering.
  The finite-dimensional range in Bernstein–Lapid §8.2 uses a compact-finite
  projector and Harish-Chandra finiteness. Here the regular values belong to
  the smooth inducing space.
- **(4)** `CoverSmoothEisensteinFunctionalEquationFor` asserts
  \(E_P(\varphi,\lambda)=E_Q(M(w,\lambda)\varphi,w\lambda)\) on the
  intersection of the two source parameter domains and the pullback of the
  target domain by `weylParameter`. The sets
  `coverMeromorphicContinuationValues` collect the available regular values
  from arbitrary representatives. The equation applies to all those values
  when the intertwining value belongs to the target inducing space. In
  particular the representatives supplied by (1) and (3) give this identity.
- **(6)** `CoverSmoothRootHyperplaneSingularitiesFor` applies to the
  Eisenstein and intertwining continuations. For each section and parameter
  point it specifies one neighborhood, finite set of roots of \(A\) in
  \(U\), and power of their product. That power of the product of linear
  root forms centered at the parameter point clears the poles at every
  point of the covering. The holomorphic numerators can vary with the
  point of evaluation. This is the local form of the root-hyperplane
  conclusion in Bernstein–Lapid §8.6.

## Kazhdan–Patterson specialization

Take the Kazhdan–Patterson cover of \(\mathrm{GL}_r\) and its standard Borel.
The subgroup \(H\) is `kpRationalPowerCenterSubgroup`, the join of the
rational diagonal lift and `kpPowerCenterPreimage`. Its maximal abelianness
is Lemma II.1.1 of Kazhdan–Patterson, expressed by
`kpAdelicTorusMaximalAbelian`. Extend \(\omega\) to \(H\) by making it
trivial on the rational diagonal lift. The two character laws agree on the
intersection, giving the continuous quasicharacter \(\omega_0\) used in
Kazhdan–Patterson §II.1. Faithfulness on the kernel is the faithfulness of
the given coefficient character. The conjugate character is obtained by
the rational permutation matrix lift. Both parabolics in this application
are the standard Borel, so the half-modulus in both covariance laws is the
half-modulus of that Borel.

The comparison for `KPCoverSmoothSectionsStatement` uses the archimedean
slice and right-level comparison for `kpCoverProjection` and
`kpCoverRationalLift`. Invariance under the lifted block unipotent radicals
gives invariance under the Borel unipotent lift, and rational diagonal
invariance combines with the power-center covariance to give the law for
\(\omega_0\) on \(H\). For the smooth automorphy conditions the center action
comparison uses `kpEisensteinSection_isCenterFinite`. The growth comparison
uses `kpEisensteinSection_exists_norm_le_iwasawaWeight` and bounds the
Iwasawa weight by a power of the adelic matrix norm. Conversely the
covariance on \(H\) and smoothness imply the defining conditions of
`kpNumberFieldEisensteinSections`. These identifications give one inducing
space, and hence one continuation family and domain per operation, for the
whole \(\mathcal F_0(\omega)\).

The diagonal characters identify the complex parameter space with
\(\mathbb C^r\). Under this identification the Iwasawa twist is the
flat-family twist, `weylParameter` is `kpWeylParameter`, and the Borel root
forms are coordinate differences up to nonzero constants. As in the
compact-finite comparison, identify the series by the rational Borel
cosets and the integral by the unipotent quotient and the covolume-one
Haar normalization. The untwisting factor in `intertwiningOperator`
gives the normalization of `IsKPIntertwiningContinuation`. Thus the
arbitrary-representative assertions in (4) and (6) apply to the domains
in the smooth Kazhdan–Patterson statement.

The Kazhdan–Patterson Eisenstein conclusion chooses its family before
quantifying over the matrix realization and smooth structure. Choose the
family and its scalar domain using one realization. At any other
realization, agreement on a sufficiently regular chamber and uniqueness
of scalar meromorphic continuation give equality on the intersection of
the two domains. Restricting the second realization's local Fréchet domain
to that intersection gives the Fréchet condition for the first family.

## Passage from archimedean holomorphic lifting

The compact-finite continuation statements and Bernstein–Krötz
Theorems 11.6–11.7 require additional analytic input for this adelic
conclusion. Theorems 11.6–11.7 lift holomorphic families of
\((\mathfrak g,K_\infty)\)-maps into smooth vectors of a Banach
representation, in the linear real reductive setting of §4.
Remark 11.8 uses a weighted space on a lattice quotient and the
finite-covolume hypothesis of that application. For genuine inducing data on
a finite covering, one also needs the lifting argument for the actual
archimedean covering group and its smooth induced representations.

The adelic reduction first separates the positive split central direction
\(A_G\), writing \(G(\mathbb A_F)=A_G\times G(\mathbb A_F)^1\), where the
second factor is the common kernel of the absolute values of rational
characters. The full fixed-level quotient can have infinite volume, as for
\(\mathrm{GL}_1/\mathbb Q\) at level \(\widehat{\mathbb Z}^{\times}\), whose
quotient has the factor \(\mathbb R_{>0}\) with measure \(dt/t\). On the
cover the simply connected positive central group lifts centrally. At a
fixed compact open finite level the norm-one quotient must be compared
with a finite union of quotients of the archimedean norm-one group by
arithmetic lattices of finite covolume, with the lift and level accounted
for. The central twist gives the recovery formula
\[
  E(ag,\varphi,\lambda)
    = e^{\langle \lambda,H_P(a)\rangle}\,
      E(g,\varphi(a\,\cdot),\lambda),\qquad a\in A_G ,
\]
with \(e^{\langle\lambda,H_P(a)\rangle}=m_P(a)^\lambda\) in the Lean
height convention. Global growth also requires control of translation in
this split central direction.

A holomorphic lifting argument near a parameter point needs a clearing
factor shared by the inducing module and a holomorphic map into the
smooth vectors of one weighted Banach representation on each lattice
quotient. The compact-finite statements give local pole clearing for
individual sections. Even on the algebraic direct sum with basis \(e_j\),
the family \(T(z)e_j=z^{-j}\) has a single pole hyperplane and unbounded
sectionwise orders, which cannot be cleared by one nonzero holomorphic
factor near \(0\). Thus common clearing on an inducing module requires a
separate argument about the Eisenstein family. A finite set of generators
could reduce clearing to finitely many sections once meromorphic equivariance
and local generation in the parameter family have been established.
The split-torus formulation
also requires a common regular domain across finite levels for each
character. A lifting proof of the series continuation must be supplemented
by analysis of the untwisted intertwining operators and of the
parameter-dependent composition in the functional equation.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein
  series*, J. Amer. Math. Soc. 37 (2024), pp.187–234.
  Theorem 2.3, p.191, §3.1, p.192, equation (6.5), §7 and §8.2–§8.6,
  including the corollary on p.226.
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`,
  SHA256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
  [Journal article](https://doi.org/10.1090/jams/1020)
- J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of
  Harish-Chandra modules*, arXiv:0812.1684v3, §4, p.20, Example 11.1,
  p.46, Theorems 11.6–11.7 and Remark 11.8, pp.49–50, and Appendix A,
  pp.50–51, in arXiv pagination.
  `bernstein-kroetz-2014-smooth-frechet-globalizations-arxiv-v3`,
  SHA256 `f5f2e79d87532c9ac46389d7eb1606e0301eac0ba7c7972ab628e278e091ca3e`.
  [ArXiv v3](https://arxiv.org/abs/0812.1684v3)
- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS
  59 (1984), §II.1, pp.107–111, especially Lemma II.1.1 and Theorem II.1.3.
  `kazhdan-patterson-1984-metaplectic-forms`,
  SHA256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
  [Journal article](https://doi.org/10.1007/BF02698770)
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein
  Series*, Cambridge University Press, 1995, I.1.1 and I.1.3, pp.2–4.
  `moeglin-waldspurger-1995-hypotheses-notation`,
  SHA256 `f629f59c8774b80b155f60ef935ceccd4c5c5c1e87a1ea793baec0875749e770`.
- Mœglin and Waldspurger, *Spectral Decomposition and Eisenstein Series*,
  II.1.5–II.1.6, pp.85–88, on the covering sum and intertwining integral.
  `moeglin-waldspurger-1995-eisenstein-definitions`,
  SHA256 `948dbfd356c2f068c1dc793a52e4c700334eb5236b740f1c775da535b747111c`.
