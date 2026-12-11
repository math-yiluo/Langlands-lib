# Per-covering forms of the smooth Eisenstein statements

`CoverSmoothEisensteinTheoremStatement` (module
`CentralCoverSmoothEisensteinStatements`) and `CoverTorusCommonDomainStatement`
(module `CentralCoverTorusCommonDomainStatement`) quantify over all finite
central coverings with a rational lift. This module states both for one
covering. It splits the smooth statement into its fixed-level parts and its
split torus parts, and it states a reduction: for one covering, the split torus
parts follow from the `K_∞`-finite theorem, the fixed-level parts for that
covering, local Fréchet meromorphy of the fixed-level intertwining
continuation for that covering, and the common domain of holomorphy for that
covering.

The module proves that each statement over all coverings is equivalent to its
per-covering form for every covering, and it derives the consequences of the
reduction. It states `CoverSmoothFixedLevelStatement`,
`CoverSmoothIntertwiningFrechetFixedLevelStatement` and
`CoverSmoothTorusReductionStatement` and does not prove them. All universe
parameters are those of `CoverSmoothEisensteinTheoremStatement`: `u` for the
number field and `v` for the covering group.

## The covering datum

Every per-covering proposition is named `<Name>For`, where `<Name>` is the
statement over all coverings, and it takes exactly the arguments `F G E π σ`:

- a number field \(F\) (`Field F`, `NumberField F`) in universe `u`;
- a group scheme \(G\) over \(F\) with `IsAffineHom G.X.hom` and
  `IsAffine G.X.left`;
- a group \(E\) with a topology in universe `v`, a topological group where
  noted below;
- homomorphisms \(\pi : E \to G(\mathbb A_F)\) (`AdelicGroupPoints F G`) and
  \(\sigma : G(F) \to E\) (`rationalSubgroup F G`).

`CoverTorusEisensteinCommonDomainStatementFor`,
`CoverTorusIntertwiningCommonDomainStatementFor`,
`CoverSmoothEisensteinTheoremStatementFor` and
`CoverTorusCommonDomainStatementFor` write these arguments in their
signatures, with the instances `Field F`, `NumberField F`,
`IsAffineHom G.X.hom`, `IsAffine G.X.left`, `Group E`, `TopologicalSpace E`
and `IsTopologicalGroup E`. The other per-covering propositions take the
arguments from the section and, as definitions, keep only the instances their
bodies use; they take `Group E` and `TopologicalSpace E` but not
`IsTopologicalGroup E`.

The hypotheses `IsFiniteCentralCovering π` and `IsRationalLift π σ` are not
part of the per-covering propositions. The statements over all coverings and
the theorems of this module take them as explicit hypotheses. The general
intertwining statements assume `LocallyOfFiniteType G.X.hom`. The
intertwining-type propositions here begin with
`∀ [LocallyOfFiniteType G.X.hom]`, so that all per-covering propositions take
the same five arguments. Inside each proposition, the remaining data and
hypotheses are those of the statement over all coverings, in the same order,
with one exception. The unipotent lifts `jU` (and `jV`) and their
`IsUnipotentLift` hypotheses come right after the hypotheses on the unipotent
radicals, because \(E\), \(\pi\) and \(\sigma\) are fixed outside.

The identity covering of \(G(\mathbb A_F)\), with \(\sigma\) the inclusion of
the rational points, is one such datum.

## The fixed-level and split torus parts

For given data, `CoverSmoothEisensteinSeriesStatement` and
`CoverSmoothIntertwiningStatement` each conclude a conjunction. The first
conjunct concerns the smooth sections of one finite level annihilated by one
ideal of finite codimension. The second concerns the smooth sections induced
from one inducing character of a split torus Levi. The four per-covering
propositions below are these conjuncts, each with its data quantified.

Bernstein–Lapid, Theorem 2.3 (1), (3), (4) and (6), and the corollary of §8.6
are the source of these formulations. The printed results concern
`K_∞`-finite automorphic data on the adelic quotient of a linear group. The
finite central coverings and the spaces of smooth sections are extensions made
in the Library. The two operations are continued in different senses.

- The Eisenstein continuation (`CoverSmoothEisensteinMeromorphicContinuationFor`)
  has one domain of holomorphy for all sections of the space. Its values on
  that domain are smooth automorphic functions. Near each parameter, the
  continuation of each section is meromorphic with values in a Fréchet space
  `UniformGrowthFrechetSpace`, with a scalar local denominator.
- The intertwining continuation (`CoverSmoothIntertwiningMeromorphicContinuationFor`)
  has its own domain of holomorphy for all sections of the source space. For
  each point of the covering, the value at that point is a meromorphic
  function of the parameter. On the domain, the values lie in the target
  space of smooth sections. No Fréchet meromorphy is asserted.

The four per-covering propositions are the following.

- `CoverSmoothEisensteinSeriesFixedLevelFor`. Let \(L\) be a finite-level
  subgroup of \(E\) (`IsFiniteLevelSubgroup π L`) contained in the preimage of
  the maximal compact \(K\). Let \(J\) be an ideal of finite codimension in
  `AdelicEnvelopingCenter`. Let \(S\) be the space
  `coverSmoothSectionsAtLevel` of smooth sections of level \(L\) annihilated
  by \(J\). Then \(S\) satisfies `CoverSmoothEisensteinMeromorphicContinuationFor`.
  This is the Library's smooth, covered form of Theorem 2.3 (1) and the
  corollary of §8.6. The Eisenstein series also satisfy
  `CoverSmoothRootHyperplaneSingularitiesFor` on \(S\), the corresponding form
  of Theorem 2.3 (6).
- `CoverSmoothEisensteinSeriesTorusFor`. The same two properties hold for
  the space `coverSmoothTorusSections` of a character \(\chi\) of a subgroup
  \(H\) of \(E\) satisfying `IsCoverTorusInducingCharacter`. This space
  contains sections of every finite level for the same \(\chi\). The
  continuation property asks for one domain of holomorphy for all of them.
- `CoverSmoothIntertwiningFixedLevelFor`. Let \(S\) and \(S'\) be the
  fixed-level spaces for the two parabolics, with the same \(L\) and \(J\).
  They satisfy `CoverSmoothIntertwiningMeromorphicContinuationFor` for the
  intertwining operator and `CoverSmoothEisensteinFunctionalEquationFor`. The
  intertwining operator satisfies `CoverSmoothRootHyperplaneSingularitiesFor`
  on \(S\). These are the Library's smooth, covered forms of Theorem 2.3 (3),
  (4) and (6).
- `CoverSmoothIntertwiningTorusFor`. The same three properties hold for the
  torus sections of \(\chi\) and of the conjugate character \(\chi'\). Here
  \(H'=xHx^{-1}\) and \(\chi'(xhx^{-1})=\chi(h)\), where \(x\) is the image
  under \(\sigma\) of the rational Weyl representative.

`CoverSmoothFixedLevelFor` is the conjunction of the two fixed-level
propositions, and `CoverSmoothTorusFor` is the conjunction of the two split
torus propositions. `CoverSmoothEisensteinTheoremStatementFor` is the
conjunction of these two.

## Fréchet meromorphy of the fixed-level intertwining continuation

`CoverSmoothIntertwiningFrechetContinuationFor regular S S' original` asserts
a continuation of `original` with one domain \(D\) for all \(\varphi\in S\)
(`IsCoverMeromorphicContinuationOn`), whose values on \(D\) lie in \(S'\), and
which is locally Fréchet meromorphic. For every linear chart
\(e : \mathbb C^n \to X\) and every \(s_0\), there are an open neighbourhood
\(W\) of \(s_0\), an exponent \(R\), a finite-level subgroup \(L\) and a
meromorphic map \(f\) on \(W\), holomorphic on the points of \(W\) that \(e\)
sends into \(D\). The map \(f\) takes values in `UniformGrowthFrechetSpace` with
exponent \(R\) and level \(L\), and its underlying functions are the continued
values on those points. The Fréchet space is taken for the trivial
homomorphism on the rational points. Its elements are therefore the
continuous right \(L\)-invariant functions on \(E\) whose derivatives have
growth exponent \(R\), with no left invariance imposed, so that sections
induced from a parabolic can lie in it. This is the clause of
`CoverSmoothEisensteinMeromorphicContinuationFor`, written for the
intertwining operator and with target membership in \(S'\) in place of
automorphy.

`CoverSmoothIntertwiningFrechetFixedLevelFor` asserts this property for the
fixed-level spaces \(S\) and \(S'\) and the intertwining operator. It takes
the data of `CoverSmoothIntertwiningFixedLevelFor`, together with
\(0 < N\) for the matrix representation. The root presentation of the second
parabolic does not enter its conclusion. The printed sources do not state it.
Bernstein–Lapid give the local Fréchet form only for Eisenstein series, in the
corollary of §8.6. Theorem 2.3 (3) continues the intertwining operator for
`K_∞`-finite data, with values in a finite-dimensional space. The Library
states the Fréchet form for the intertwining operator because the reduction
below uses it for the intertwining operators of smooth sections. The
Markdown of `CentralCoverSmoothEisensteinStatements` describes a route to the
fixed-level Eisenstein clause through a Schwartz lifting theorem of the kind
of Bernstein–Krötz, Theorem 11.6. A similar route to the intertwining clause
has to take account of the twists in the definition of the intertwining
operator. Let \(T_P(\lambda)\) be multiplication by
\(x\mapsto\exp\langle\lambda,H_P(\pi x)\rangle\) on functions on \(E\); this
is the factor `heightPower λ (π x)` of `parameterTwist`. Let \(T_Q(\mu)\) be
multiplication by \(x\mapsto\exp\langle\mu,H_Q(\pi x)\rangle\). No
half-modulus enters these twists. Any modulus factor is carried by the
sections themselves: the torus sections `coverSmoothTorusSections` contain the
half-modulus of \(P\) in their equivariance condition. Bernstein–Lapid, §2.2,
likewise multiply by the \(\lambda\)-power alone. Let \(I_w\) be the integral of
`intertwiningIntegral` on twisted functions,
\(f\mapsto\bigl(e\mapsto\int f(\sigma(w)^{-1}\iota_V(v)e)\,dv\bigr)\). Then
`intertwiningOperator` is \(M(\lambda)=T_Q(w\lambda)^{-1}I_wT_P(\lambda)\).
Write \(R\) for right translation. The integral \(I_w\) commutes with
\(R(g)\), because right translation by \(g\) acts on \(e\) to the right of
the left factor \(\sigma(w)^{-1}\iota_V(v)\) inside the integral. The sections
in \(S\) are untwisted, and right translation of the induced representation
acts on them by the transported action
\(\Pi_P(\lambda)=T_P(\lambda)^{-1}RT_P(\lambda)\); on the target the action is
\(\Pi_Q(\mu)=T_Q(\mu)^{-1}RT_Q(\mu)\). Where the intertwining integral
converges absolutely,
\[
M(\lambda)\,\Pi_P(\lambda)(g)
=T_Q(w\lambda)^{-1}I_wR(g)T_P(\lambda)
=T_Q(w\lambda)^{-1}R(g)I_wT_P(\lambda)
=\Pi_Q(w\lambda)(g)\,M(\lambda).
\]
So \(M(\lambda)\) intertwines \(\Pi_P(\lambda)\) with \(\Pi_Q(w\lambda)\),
not ordinary right translation with itself. The route needs two conditions on
the actual covered family, which the printed sources do not supply for
genuine coverings.

- *Holomorphic preimages for the transported action.* Near each
  \(\lambda_0\) there are finitely many `K_∞`-finite generators \(\xi_j\) of
  the fixed-level space and Schwartz functions \(F_j(\lambda,\varphi)\) on the
  archimedean group, holomorphic in \(\lambda\), with
  \(\varphi=\sum_j\Pi_P(\lambda)(F_j(\lambda,\varphi))\,\xi_j\).
  Bernstein–Krötz, Theorem 11.6, constructs such preimages for a real induced
  representation with a fixed compact-finite seed and the action
  \(\Pi_{\sigma,\lambda}\) on its compact realization.
- *Uniform continuity.* The operators \(\Pi_Q(\mu)(F)\) act continuously on
  the Fréchet spaces of uniform growth at the fixed level, locally uniformly
  in \(\mu\) and in the Schwartz seminorms of \(F\).

Granting both, integrating the displayed covariance against
\(F_j(\lambda,\varphi)\) gives
\(M(\lambda)\varphi=\sum_j\Pi_Q(w\lambda)(F_j(\lambda,\varphi))
\,M(\lambda)\xi_j\) where the intertwining integral converges absolutely. The
finite-dimensional continuation of \(M(\lambda)\xi_j\) is then carried to
\(\varphi\) by operators continuous on the Fréchet spaces. Right translation
by the lifted archimedean compact commutes with \(T_P(\lambda)\) and
\(T_Q(\mu)\), because the Iwasawa heights are right invariant under the
Iwasawa compact, and it commutes with \(I_w\) as every right translation
does. Averages over that compact therefore commute with the intertwining
operator, which the route below uses.

## What a proof of the fixed-level parts needs

This module states `CoverSmoothFixedLevelFor` and
`CoverSmoothIntertwiningFrechetFixedLevelFor`, and the statements
`CoverSmoothFixedLevelStatement` and
`CoverSmoothIntertwiningFrechetFixedLevelStatement` over all coverings, and
does not prove them. They enter
`coverSmoothEisensteinTheoremStatementFor_of_torusReduction` and
`coverSmoothEisensteinTheorem_of_torusReduction` as hypotheses. A proof by
archimedean holomorphic lifting, along the route of the previous section and
of the section on archimedean holomorphic lifting in the Markdown of
`CentralCoverSmoothEisensteinStatements`, needs three inputs that the printed
sources do not supply for genuine coverings.

1. *Lifting for inducing data of finite length.* Bernstein–Krötz,
   Theorem 11.6, constructs holomorphic Schwartz preimages \(f(\lambda,v)\)
   with \(\Pi_{\sigma,\lambda}(f(\lambda,v))\xi=v\) for the compact-finite
   seed \(\xi\) of Theorem 11.5. Theorem 11.5 assumes that the inducing
   Harish-Chandra module \(V_\sigma\) of the Levi factor is irreducible and
   unitarizable. The Library's form of Theorem 11.6,
   `HolomorphicSchwartzPreimagesStatement`, accordingly assumes
   `IsAdmissibleUnitaryInducingData`: a continuous, topologically
   irreducible, admissible representation on a Hilbert space that preserves
   the norm. As a representation of the archimedean covering group, the space
   of sections of one finite level annihilated by one ideal of finite
   codimension is induced from a space of automorphic forms on the covering
   of the Levi factor, of a corresponding level and annihilated by an ideal
   of finite codimension. This inducing module has finite length, but in
   general it is neither irreducible nor unitarizable. A proof needs the
   theorem of Bernstein–Krötz for inducing data of finite length that are
   neither irreducible nor unitarizable, on the archimedean covering group.
2. *The archimedean group as a real reductive group.* Bernstein–Krötz state
   Theorems 11.5–11.7 for a linear real reductive group. The Library states
   them (`HolomorphicSchwartzPreimagesStatement`,
   `HolomorphicFamilyLiftingStatement`) for a finite central cover of a group
   with a `RealReductiveGroup` structure, with a `ParabolicPair` and the
   compact picture of induction. A proof needs an identification of the
   archimedean part of `AdelicGroupPoints F G`, and of its preimage in the
   covering \(E\), with such a group and such a cover. The identification
   carries the parabolic, the maximal compact and the fixed-level sections to
   the parabolic pair, the maximal compact of the cover and the compact
   picture. `RealReductiveGroup` asks for a linear realization whose image is
   stable under a positive involution \(\dagger\). The matrix representation
   `rho : MatrixRepresentation G (Fin N)` of the statements, with
   `IsClosedSubgroup rho`, need not have this property. A conjugate
   realization stable under the transpose comes from Mostow's theorem on
   self-adjoint groups. This module contains no such identification.
3. *The two conditions of the route.* These are the holomorphic preimages for
   the transported action \(\Pi_P(\lambda)\) on the adelic fixed-level space,
   and the continuity of the operators \(\Pi_Q(\mu)(F)\) on the Fréchet
   spaces `UniformGrowthFrechetSpace` of one level, locally uniformly in
   \(\mu\) and in the Schwartz seminorms of \(F\). Both are named in the
   previous section. The first is the lifting of the first input, for the
   actual covered family and after the identification of the second input,
   written for the transported action.

The module states none of these inputs in Lean. The fixed-level
propositions carry them.

## The common domain for one covering

`CoverTorusEisensteinCommonDomainStatementFor` and
`CoverTorusIntertwiningCommonDomainStatementFor` have the conclusions of
`CoverTorusEisensteinCommonDomainStatement` and
`CoverTorusIntertwiningCommonDomainStatement` unchanged. These are one domain
of holomorphy for the Eisenstein series, and one for the intertwining
operators, of all sections in `coverCompactFiniteTorusSections` of every
finite level. The intertwining operators take values among the smooth torus
sections of the conjugate character. `CoverTorusCommonDomainStatementFor` is
their conjunction.

## Statements over all coverings

`CoverSmoothFixedLevelStatement` asserts `CoverSmoothFixedLevelFor` for every
covering datum with `IsFiniteCentralCovering π` and `IsRationalLift π σ`.
`CoverSmoothIntertwiningFrechetFixedLevelStatement` asserts
`CoverSmoothIntertwiningFrechetFixedLevelFor` for every such covering datum.

`CoverSmoothTorusReductionStatement` asserts the following for every covering
datum with these two hypotheses. Suppose that `CoverEisensteinTheoremStatement`,
`CoverSmoothFixedLevelFor F G E π σ`,
`CoverSmoothIntertwiningFrechetFixedLevelFor F G E π σ` and
`CoverTorusCommonDomainStatementFor F G E π σ` hold. Then
`CoverSmoothTorusFor F G E π σ` holds.

Its hypotheses have the following roles.

- `CoverEisensteinTheoremStatement` is the Library's statement of
  Bernstein–Lapid, Theorem 2.3 (1), (3), (4) and (6), for `K_∞`-finite
  sections on all finite central coverings in the same universes. The
  extension to finite central coverings is the Library's. It enters as the
  Library states it.
- The fixed-level parts for the covering contain the archimedean input for
  Eisenstein series, the passage from `K_∞`-finite to smooth sections of one
  fixed level. The Markdown of `CentralCoverSmoothEisensteinStatements`
  discusses this passage in its section on archimedean holomorphic lifting.
  The reduction has no separate hypothesis for an archimedean lifting theorem,
  such as Bernstein–Krötz, Theorem 11.6. Such a theorem enters only through
  the fixed-level hypotheses.
- The fixed-level Fréchet meromorphy of the intertwining continuation is the
  corresponding archimedean input for intertwining operators. The fixed-level
  intertwining part gives only pointwise meromorphy and target membership.
  The route below applies `K_∞`-isotypic projections to the continued
  intertwining operators and removes singularities in a Fréchet space, and
  both steps need the local Fréchet form.
- The common domain for the covering is the input that is uniform over the
  levels. `coverTorusCommonDomain_of_smooth` proves that
  `CoverSmoothEisensteinTheoremStatement` implies
  `CoverTorusCommonDomainStatement`. A reduction of the smooth statement to
  the other inputs alone would therefore also prove the common domain.
  The Markdown of `CentralCoverTorusCommonDomainStatement` explains why the
  common domain is not a formal consequence of the per-section results.

The reduction thus isolates the step from one level at a time to all levels at
once, for a fixed torus inducing character. One route to it runs as follows.
This module does not carry it out.

1. *A level stable under the archimedean compact.* Let \(\varphi\) be a
   smooth torus section. It lies in a fixed-level space for some admissible
   level \(L\) and ideal \(J\). The archimedean isotypic projections need not
   preserve \(L\), even for a split torus and a two-sheeted covering of
   \(\mathrm{GL}_1\). Let \(\widetilde K_\infty\) be the preimage in \(E\) of
   the archimedean part of \(K\). It is compact, because the covering is
   finite. For \(k\in\widetilde K_\infty\) and \(\ell\) over \(G(\mathbb A_f)\),
   the images of \(k\) and \(\ell\) commute in \(G(\mathbb A_F)\). Hence
   \(k\ell k^{-1}\ell^{-1}\) lies in the finite central kernel of \(\pi\). This
   commutator is continuous in \((k,\ell)\) and multiplicative in \(\ell\).
   By compactness of \(\widetilde K_\infty\), the subgroup \(L'\) of the
   elements of \(L\) that commute with all of \(\widetilde K_\infty\)
   contains a neighbourhood of \(1\) over \(G(\mathbb A_f)\). So \(L'\) is
   again an admissible level, and \(\varphi\) has level \(L'\). Right
   translation by \(\widetilde K_\infty\) preserves level \(L'\), the
   annihilation by \(J\) and the torus equivariance. Let \(e_\tau\) be the
   isotypic projection for an irreducible representation \(\tau\) of
   \(\widetilde K_\infty\). Then \(e_\tau\varphi\) is a compact-finite torus
   section of level \(L'\) annihilated by \(J\), and the common domain
   applies to it.
2. *Compatibility of the projections.* On the regular region, \(e_\tau\)
   commutes with the Eisenstein series. The average over
   \(\widetilde K_\infty\) can be exchanged with the absolutely convergent sum
   over \(P(F)\backslash G(F)\), and the Iwasawa twist is right invariant
   under \(\widetilde K_\infty\). The same holds for the intertwining
   integral, whose source and target twists are both right invariant under
   \(\widetilde K_\infty\). The Fréchet clauses supply germs in spaces of
   uniform growth at some finite level. Shrinking that level as in step 1
   embeds such a space continuously into the space at a level centralized by
   \(\widetilde K_\infty\), with the same seminorms. On the latter,
   \(e_\tau\) is continuous. By uniqueness of meromorphic continuation,
   \(e_\tau\) then commutes with the fixed-level continuations on their
   domains. The compact-finite continuations of the common domain agree with
   these on the intersection of the domains.
3. *Local removal.* The following device is used repeatedly. Let \(V\) be a
   Fréchet space of uniform growth, \(f\) a holomorphic map from a
   neighbourhood of \(\lambda_0\) to \(V\) and \(h\) a scalar holomorphic
   function, not identically zero. Let \(\Lambda\) be a family of continuous
   linear functionals on \(V\) that separates points, such that each
   \(\ell(f)/h\) with \(\ell\in\Lambda\) extends holomorphically to one
   polydisc around \(\lambda_0\). Choose coordinates in which \(h\) is a unit
   times a Weierstrass polynomial in the last variable. The Cauchy integral of
   \(f/h\) over a circle in the last variable that avoids the zeros of \(h\)
   is holomorphic into \(V\), since \(V\) is complete. Each \(\ell\in\Lambda\)
   carries it to the holomorphic extension of \(\ell(f)/h\), so it extends
   \(f/h\). Two families are used for \(\Lambda\). Point evaluations
   separate points. So do the functionals "evaluate after \(e_\tau\)", for
   all \(\tau\) and all points, because a continuous function on \(E\) whose
   isotypic projections all vanish is zero.
4. *Eisenstein series.* Let \(\lambda_0\) be a point of the common domain
   \(D\) for the Eisenstein series. Near \(\lambda_0\), the fixed-level
   continuation of \(\varphi\) is \(f(\lambda)/h(\lambda)\), with \(h\) scalar
   and \(f\) holomorphic into a Fréchet space \(V\) of uniform growth. By step
   2, "evaluate after \(e_\tau\)" carries \(f/h\) to the continuation of the
   Eisenstein series of \(e_\tau\varphi\), which is holomorphic on \(D\). Step
   3 extends \(f/h\) holomorphically to a connected neighbourhood \(B\) of
   \(\lambda_0\), with value \(u\) at \(\lambda_0\). The value \(u\) is
   smooth, of moderate growth, left invariant and of finite level, because
   these properties hold on a dense set of \(B\) and are closed in \(V\).
   Center-finiteness needs a uniform bound, since the ideal annihilating the
   fixed-level value may vary with the parameter. For each \(k\), the set of
   parameters in \(B\cap D_L\) at which the center orbit of the value spans
   at most \(k\) dimensions is closed in \(B\cap D_L\). Here \(D_L\) is the
   fixed-level domain. The condition says that all
   \((k+1)\times(k+1)\) determinants of the numbers
   \((z_i\,\cdot\,\text{value})(g_j)\) vanish. Each element of the center acts
   continuously from \(V\) to functions on \(E\) with point evaluation. These
   sets cover the nonempty open set \(B\cap D_L\). By the Baire category
   theorem one of them contains a nonempty open set. There the determinants
   vanish, and they are holomorphic on the connected set \(B\). So they
   vanish at \(\lambda_0\), and the center orbit of \(u\) spans at most \(k\)
   dimensions. This gives one domain \(D\) for the sections of all levels.
5. *Intertwining operators.* The same argument applies to the fixed-level
   intertwining continuation. It uses the local Fréchet form from
   `CoverSmoothIntertwiningFrechetFixedLevelFor` and the common domain for
   the intertwining operators. Here center-finiteness needs no Baire
   argument. The Fréchet hypothesis puts the values on its domain into the
   fixed-level target space, whose ideal \(J\) is fixed, and annihilation by
   \(J\) is closed in the Fréchet space. The extended values are equivariant
   for the conjugate character, by the identity theorem from the regular
   region. Steps 5 to 7 assume \(0<N\); step 8 treats \(N=0\).
6. *Functional equation.* The fixed-level functional equation applies only
   where the conjugate parameter lies in a domain shared by all sections of
   the fixed-level target space. This space is larger than the torus sections
   of the conjugate character, so the torus equation does not follow from it
   directly. Fix \(\varphi\), \(\lambda\) and the three witnesses of the
   conclusion: a value \(E_P\) of a continuation of the Eisenstein series of
   \(\varphi\) alone, holomorphic at \(\lambda\); a value \(M'\) of a
   continuation of the intertwining operator of \(\varphi\) alone,
   holomorphic at \(\lambda\), with \(M'\) a torus section of the conjugate
   character; and a family \(\mathcal E_Q\) of continuations of the
   Eisenstein series of all those torus sections, with one domain containing
   \(w\lambda\), and \(E_Q=\mathcal E_Q(M')(w\lambda)\). Steps 4 and 5 are not
   needed here.
   - *Regularity.* A scalar witness gives holomorphy at \(\lambda\) of each
     point evaluation of the meromorphic continuation, which is unique. The
     fixed-level Fréchet germ near \(\lambda\) and step 3, with point
     evaluations, make the germ holomorphic at \(\lambda\) with value the
     witness. This applies to \(E_P\) with the fixed-level Eisenstein germ,
     to \(M'\) with the fixed-level Fréchet intertwining germ, and to
     \(E_Q\) at \(w\lambda\) with the fixed-level Eisenstein germ of \(M'\).
     In particular \(E_P\), \(M'\) and \(E_Q\) are continuous. By step 2,
     \(e_\tau E_P\) and \(e_\tau M'\) are the values at \(\lambda\) of the
     holomorphic extensions of the continuations for \(e_\tau\varphi\).
   - *Expansion.* `CoverEisensteinTheoremStatement` places the regular
     values of the intertwining operator of \(e_\tau\varphi\) in a
     finite-dimensional space of automorphic sections. Let \(U\) be the span
     of these values. Its elements are compact-finite torus sections of the
     conjugate character. Choose a basis \(u_1,\dots,u_m\) of \(U\) and points
     \(g_1,\dots,g_m\) with \(\det(u_j(g_i))\neq0\). The coefficients
     \(c_j\) of the regular values in this basis are fixed linear
     combinations of the evaluations at the \(g_i\). They therefore extend
     meromorphically, holomorphic wherever the Fréchet germ of the
     intertwining operator of \(\varphi\) is holomorphic, so at \(\lambda\).
     Independence of the \(u_j\) matters: an expansion in dependent sections
     can have coefficient poles that cancel. By uniqueness,
     \(e_\tau M'=\sum_j c_j(\lambda)u_j\).
   - *Comparison.* Apply the `K_∞`-finite functional equation of
     `CoverEisensteinTheoremStatement` to \(e_\tau\varphi\). Take the
     sections \(u_j\) with the coefficients \(c_j\), the family
     \(\mathcal E_Q(u_j)\) for the Eisenstein series of the \(u_j\), and for
     \(e_\tau\varphi\) the projection of the extended Fréchet germ. This
     gives \(e_\tau E_P=\sum_j c_j(\lambda)\,\mathcal E_Q(u_j)(w\lambda)\). On
     the other side, the Eisenstein series of \(e_\tau M'\) is
     \(\sum_j c_j(\lambda)\) times that of \(u_j\), for \(\lambda\) fixed. The
     same identity holds for the meromorphic continuations in the second
     parameter, which are unique. At \(w\lambda\), each \(\mathcal E_Q(u_j)\)
     is holomorphic, and \(e_\tau E_Q\) is the value of the holomorphic
     extension for \(e_\tau M'\) by step 2. Hence
     \(e_\tau E_Q=\sum_j c_j(\lambda)\,\mathcal E_Q(u_j)(w\lambda)\). So
     \(e_\tau E_P=e_\tau E_Q\) for every \(\tau\), and \(E_P=E_Q\) because a
     continuous function is determined by its isotypic projections.
7. *Root hyperplanes.* The singularity condition concerns each continuation
   of one section. It follows from the fixed-level part for a level and ideal
   of that section.
8. *The case \(N=0\).* The Fréchet hypotheses require \(0<N\), while the
   torus intertwining part admits every \(N\). For \(N=0\), the general
   linear group of size zero is the base point. A closed immersion into it
   forces \(G\) to be the trivial group, so \(G(\mathbb A_F)\) is a point and
   \(E\) is the finite kernel of \(\pi\). In the torus intertwining part, the
   matrix representation enters only through the moderate growth condition of
   `HasModerateGrowth` in the section spaces. The Eisenstein series and the
   intertwining operator do not depend on it. Every function on a finite set
   satisfies that condition with exponent \(0\), whatever the norm. Hence the
   section spaces for \(N=0\) coincide with those for the trivial
   one-dimensional representation, which is a closed immersion for trivial
   \(G\). The case \(N=0\) of the whole torus intertwining part thus follows
   from the case \(N=1\).

## Proofs in this module

- `coverSmoothEisensteinTheoremStatement_iff_forall` proves
  `CoverSmoothEisensteinTheoremStatement ↔ ∀ F G E π σ,
  IsFiniteCentralCovering π → IsRationalLift π σ →
  CoverSmoothEisensteinTheoremStatementFor F G E π σ`. The general
  statements quantify over \(E\), \(\pi\), \(\sigma\), the unipotent lifts and
  the two covering hypotheses in the middle of their data. Both directions
  only reorder these arguments. They split the fixed-level and split torus
  conjuncts of the conclusions, or reassemble them.
- `coverTorusCommonDomainStatement_iff_forall` proves the same equivalence
  for `CoverTorusCommonDomainStatement` and
  `CoverTorusCommonDomainStatementFor`, again by reordering arguments.
- `coverSmoothFixedLevel_of_smooth` proves that
  `CoverSmoothEisensteinTheoremStatement` implies
  `CoverSmoothFixedLevelStatement`. It takes the first component of the
  per-covering statement given by the equivalence.
- `coverSmoothEisensteinTheoremStatementFor_of_torusReduction` proves, for one
  covering datum with the two covering hypotheses, that the reduction,
  `CoverEisensteinTheoremStatement`, `CoverSmoothFixedLevelFor`,
  `CoverSmoothIntertwiningFrechetFixedLevelFor` and
  `CoverTorusCommonDomainStatementFor` give
  `CoverSmoothEisensteinTheoremStatementFor`. The fixed-level component is the
  hypothesis, and the split torus component is the reduction applied to the
  hypotheses.
- `coverSmoothEisensteinTheorem_of_torusReduction` proves that the reduction,
  `CoverEisensteinTheoremStatement`, `CoverSmoothFixedLevelStatement`,
  `CoverSmoothIntertwiningFrechetFixedLevelStatement` and
  `CoverTorusCommonDomainStatement` give
  `CoverSmoothEisensteinTheoremStatement`. It applies the previous theorem to
  every covering and uses both equivalences.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein
  series*, J. Amer. Math. Soc. 37 (2024), pp.187–234. Theorem 2.3 (1), (3),
  (4) and (6), p.191, and the corollary of §8.6, p.226.
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`,
  SHA256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
  [Journal article](https://doi.org/10.1090/jams/1020)
- J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of
  Harish-Chandra modules*, arXiv:0812.1684v3, §11.3, Theorems 11.5 and
  11.6, pp.48–49, in arXiv pagination.
  `bernstein-kroetz-2014-smooth-frechet-globalizations-arxiv-v3`,
  SHA256 `f5f2e79d87532c9ac46389d7eb1606e0301eac0ba7c7972ab628e278e091ca3e`.
  [ArXiv v3](https://arxiv.org/abs/0812.1684v3)
