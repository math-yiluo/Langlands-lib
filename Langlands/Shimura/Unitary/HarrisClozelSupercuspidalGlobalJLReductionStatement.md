# Global Jacquet–Langlands for the Harris division algebra, from three inputs

`Langlands.Shimura.HarrisClozel.HarrisClozelSupercuspidalGlobalJLReductionStatement` is the
implication

`GroupSchemeL2RestrictedTraceFactorizationStatement →
 DivisionAlgebraHeckeClassFinitenessStatement →
 JacquetLanglandsCharZeroStatement.{0, 0, 0} →
 HarrisClozelSupercuspidalGlobalJLStatement`.

The module states the implication and does not prove it. It introduces no data: the four
propositions are imported from the modules
`Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement`,
`Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement`,
`Langlands.JacquetLanglands.Statements` and
`Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLStatement`.

## The three premises

### Restricted trace factorization

`GroupSchemeL2RestrictedTraceFactorizationStatement` concerns a connected reductive group `G`
over a number field `F`. It fixes compact open subgroups `U_p` of `G(F_p)` at the finite
places. They form a uniformly integral family, and every adelic point has its component at
`p` in `U_p` for all but finitely many `p`. It also fixes Haar measures `μ_p` with
`μ_p(U_p) = 1` for almost all `p` and a Haar measure on `G(F_∞)`. For every closed irreducible
invariant subspace `P` of the canonical quotient `L²` of `G` it gives:

- an irreducible admissible local factor `ρ_p` at every finite place `p`, which occurs in `P`
  and is, up to equivalence, the only irreducible smooth representation of `G(F_p)` occurring
  in `P`;
- an irreducible unitary archimedean factor `σ`, realized isometrically in `P` and unique in
  the same sense;
- a finite set `Ebad` of finite places, outside which `P` has nonzero `U_p`-fixed vectors and
  the `U_p`-fixed vectors of `ρ_p` form a line;
- at every finite place where the `U_p`-fixed vectors of `ρ_p` form a line, one character of
  the Hecke algebra of `(G(F_p), U_p)`. It is bounded by the `L¹` norm, compatible with the
  involution, and the Hecke algebra acts by it on the `U_p`-fixed vectors of `P` and of `ρ_p`;
- a constant `c > 0` for the trace formula below.

Let `S ⊇ Ebad` be a finite set of finite places, let `f_∞` be integrable on `G(F_∞)` with
`σ(f_∞)` trace class, and let `f_p` be Schwartz–Bruhat functions on `G(F_p)`. Let `f` be the
restricted product of `f_∞`, the `f_p` for `p ∈ S` and the indicators of `U_p` for `p ∉ S`.
Suppose that `f` is integrable and that the compression of the integrated action of `f` on
the canonical `L²` to `P` is trace class. Then the trace of that compression is
`c · tr σ(f_∞) · ∏_{p ∈ S} Θ_{ρ_p}(f_p)`.

### Finiteness of Hecke classes on the division side

`DivisionAlgebraHeckeClassFinitenessStatement` concerns a number field `E` with compact
additive adelic quotient and a cuspidal realization `S` of `GL_n`, `n = r + 1`, over `E`
that is trivial on the split centre. Let `A` be a central division algebra of dimension `n²`
over `E` with connected reductive unit group `G'`. Let `Ω` be a finite set of finite places at
each of which the completion of `A` is a division algebra or a matrix algebra. Fix matrix
charts of the completions at the finite places outside `Ω` and at infinity. Then for every
family of closed irreducible invariant subspaces of the canonical `L²` of `G'` whose inclusions
form a Hilbert sum, only finitely many members are in the Hecke class of `S` off `Ω`
(`IsInHeckeClass`). A member is in that class when two conditions hold:

- at every finite place outside `Ω`, read in the chart, it and the space of `S` have nonzero
  vectors fixed by `GL_n` of the integers on which the spherical Hecke algebra acts by the same
  character;
- some closed irreducible `GL_n(E_∞)`-invariant subspace of the cuspidal closure of `S` maps
  isometrically into it, intertwining the archimedean actions through the chart at infinity.

It is the form, for the members of a Hilbert sum decomposition, of the Corollary of
Deligne–Kazhdan–Vignéras B.1.e. That Corollary bounds the conductors at the places of `Ω`
and gives one compact open subgroup under which all such representations have fixed vectors;
finiteness then follows from the finiteness of multiplicities (their Appendix 2).

### The local correspondence

`JacquetLanglandsCharZeroStatement.{0, 0, 0}` is the local Jacquet–Langlands correspondence
for a central division algebra `D` of dimension `n²` over a nonarchimedean local field `F` of
characteristic zero. The Jacquet–Langlands relation is the graph of a bijection between the
isomorphism classes of irreducible essentially square-integrable smooth representations of
`GL_n(F)` and of irreducible admissible smooth representations of `Dˣ`. It is compatible with
central characters and with twists. The universe parameters are those of the field and of
the two representation spaces; the implication uses all three at level `0`.

## The conclusion

`HarrisClozelSupercuspidalGlobalJLStatement` concerns a central simple division algebra `A`
of degree `r + 1` over a CM field `E` with an involution of the second kind. `A` is a division
algebra at a finite place `v` and at its conjugate `w ≠ v` and is split at every other finite
place. The source is a cuspidal realization of `GL_(r+1)` over `E` with these properties: it
is trivial on the split centre; it has a unitary central character and a unitary form
computing the band inner product; its local components are irreducible and admissible at
every finite place and square-integrable and supercuspidal at `v` and `w`. The statement
produces one closed irreducible invariant subspace `T` of the canonical quotient `L²` of the
unit group of `A`. At every finite place an irreducible admissible representation embeds
equivariantly into `T`. At `v` and `w` it is a Jacquet–Langlands partner of the source
component; at the other finite places it agrees with the source component in a matrix chart.
`T` and the source share an archimedean constituent.

## Why the implication holds

The published existence assertion is Clozel 1991, Théorème 3.3(i). Clozel attributes it to
Vignéras (a special case of her Théorème 1e) and to the comparison of trace formulas for
`GL(n)` and `Dˣ` of Arthur–Clozel, Theorem B. The argument below is not taken from these
sources. It is a derived application of the simple trace comparison proved in the Library.
It places both special test functions at the division places of `A`, whereas the global
comparison of Deligne–Kazhdan–Vignéras B.1.a puts the supercuspidal test outside the ramified
set. It uses neither the involution of `A` nor the CM structure of `E`, except that `A` splits
at the infinite places because `E` is totally complex. Write `G'` for the unit group of `A`.

1. **Test functions.** By Deligne–Kazhdan–Vignéras, Introduction §e (printed p. 35), the trace
   formula becomes simple when the test is a supercuspidal function at one place and is
   supported on the regular elliptic set at another. At `v`, the construction starts on
   `GL_(r+1)` from the determinant cutoff of a matrix coefficient of the supercuspidal
   component `π_v`: the function `g ↦ ℓ(π_v(g⁻¹) x)` where `0 ≤ ord(det g) < r + 1`, and `0`
   elsewhere. It has vanishing constant terms. On `G'` it starts from a fixed nonzero multiple
   of the reduced-norm cutoff of a matrix coefficient of the Jacquet–Langlands partner `τ_v`: the
   function `y ↦ k(τ_v(y⁻¹) u)` where `0 ≤ ord(y) < (r + 1)²`, and `0` elsewhere. Here
   `ord(y)` is the order of the determinant of left multiplication by `y`, which is `r + 1`
   times the order of the reduced norm, so the two windows correspond. For coefficients of
   equal value at the identity the two cutoffs have matching orbital integrals
   (`supercuspidalCoefficientDivisionMatching`; coefficients of square-integrable
   representations are treated in Introduction §g). Translating both tests by the same
   central scalar preserves matching and vanishing constant terms, because the translation
   moves corresponding conjugacy classes together and leaves their centralizers unchanged.
   Linear combinations of matching pairs also match. The test pair at `v` used below is a
   linear combination of central translates of the two cutoffs, chosen in step 4. At `w` the
   two tests match and are supported on the regular elliptic sets. Let `Ω` be a finite set
   of finite places containing `v` and `w`, outside which the source is unramified. At the
   split places of `Ω` the two tests correspond through matrix charts. Outside `Ω` they are
   spherical and correspond through the charts, and at all but finitely many places they are
   the indicators of the maximal compact subgroups.
2. **Trace identity.** For such tests the two tests are adelic test functions, the
   integrated actions on the full canonical quotients are trace class,
   `tr R'(f') = c · tr R(f)` for one constant `c > 0`, and `R(f)` has cuspidal image
   (`divisionAlgebraCuspidalRangeProductTraceComparison_of_prerequisites`).
3. **Spectral expansion and isolation.** The canonical `L²` of `G'` is a Hilbert sum of closed
   irreducible invariant subspaces, because the quotient is compact. The cuspidal closure of
   the source is one irreducible summand of a Hilbert sum of the cuspidal part on the `GL`
   side. The first premise writes the trace on each summand as a product of local characters.
   Varying the spherical factors outside `Ω` isolates the summands with the spherical Hecke
   characters of the source at every place outside `Ω`. On the `GL` side only the source
   summand remains, because discrete cuspidal summands are determined by their Hecke
   characters at almost all places. On the `G'` side, the archimedean trace class property
   and the separation of archimedean characters then keep only the summands of this spherical
   class that share an archimedean constituent with the source. These summands satisfy both
   conditions of `IsInHeckeClass`, and only now does the second premise apply: they are
   finitely many.
4. **The places of `Ω`.** After this isolation the identity is an equality between the trace
   of the source summand and a finite sum over division summands. Each side is a coefficient
   times a product over the places of `Ω` of local traces, and the factors at these places
   can still be varied independently. At a split place of `Ω` both sides use the same test
   through the chart. At `w` the matching trace identity of Deligne–Kazhdan–Vignéras B.2.a
   (printed p. 83), with sign `(-1)^r`, computes the division traces on matching regular tests
   through the traces on `GL_(r+1)`. The third premise supplies the partners `τ_v` and `τ_w`.
   Local characters of finitely many inequivalent irreducible representations are linearly
   independent: at split places on all tests, and at `w` on the regular set. The latter holds
   because that set is dense and the irreducible smooth representations of the division group
   are finite-dimensional.

   The test pair at `v` is chosen for the finite family of division summands of step 3. A
   nonzero trace of the reduced-norm cutoff alone does not identify `τ_v`: unramified twists
   of `τ_v` close to `τ_v` also have nonzero trace. Coefficient orthogonality
   (Deligne–Kazhdan–Vignéras, Introduction §g) compares representations with the same central
   behaviour. Let `ϖ` be a uniformizer of `E_v`, viewed as a central element of both local
   groups. If `ϖ` acts on an irreducible representation `ρ` of the division group by the same
   scalar as on `τ_v`, the integrand of the trace of the cutoff on `ρ` is invariant under
   `ϖ`. The integral is then one over the compact group `D_vˣ/ϖ^ℤ`, and Schur orthogonality
   gives trace zero unless `ρ` is equivalent to `τ_v`. The partners `π_v` and `τ_v` have the
   same scalar `c₀` by which `ϖ` acts; this follows from the character relation of the pair.
   For each member of the finite family on whose component at `v` the element `ϖ` acts by a
   scalar `c ≠ c₀`, replace the test pair at `v` by its translate by `ϖ` minus `c` times
   itself. The new pair still matches and its `GL` test still has vanishing constant terms.
   Its division trace vanishes on that component and on every component on which the old one
   vanished. Its `GL` trace is `c₀ − c` times the old one, so it stays nonzero. After these
   finitely many steps the `GL` trace at `v` is nonzero, and every member of the family with
   a nonzero trace at `v` has component `τ_v` there.

   Fix this test pair at `v`. Product separation over the remaining places of `Ω` then shows
   that the coefficients of the division summands matching the source at all those places,
   each multiplied by its trace at `v`, sum to `(-1)^r` times the coefficient of the source
   summand times its trace at `v`. That number is nonzero, so one of the summands, `T`, has a
   nonzero product. Its trace at `v` is nonzero, so its component at `v` is `τ_v`. `T` matches
   the source at every place of `Ω`.
5. **The other places.** Outside `Ω`, the common spherical Hecke characters on the fixed
   lines determine the unramified components, so the components of `T` agree with those of
   the source in the charts. The archimedean constituent comes from step 3.

The other inputs of this argument are proved in the Library:

- the product trace comparison on the cuspidal range:
  `divisionAlgebraCuspidalRangeProductTraceComparison_of_prerequisites`, applied to
  `divisionAlgebraCuspidalSimpleTraceComparison` and `divisionAlgebraRestrictedTestRegularity`;
- the compact quotient: `divisionAlgebraUnitsCompactQuotient`;
- the Hilbert sum decomposition: `groupSchemeCompactQuotientL2Decomposition`;
- the isolation of discrete cuspidal summands:
  `DiscreteHeckeIsolation.generalLinearDiscreteCuspidalHeckeIsolation`;
- archimedean trace class: `archimedeanUnitaryTraceClass`;
- character separation: `archimedeanUnitaryCharacterSeparation_of_traceClass`;
- the matching trace identity: `jacquetLanglandsMatchingTrace`;
- the local matching of supercuspidal coefficients: `supercuspidalCoefficientDivisionMatching`.

The remaining steps are elementary: central translation of matching pairs, orthogonality of
cutoff coefficients against representations on which `ϖ` acts by the same scalar, equality of the scalar action of `ϖ`
on a Jacquet–Langlands pair, linear independence of local characters and product separation.
The three premises are the inputs that the Library states without proof.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §3.1, Théorème 3.3(i), printed
  pp. 107–108: the existence of the global transfer to the division algebra, attributed there
  to Vignéras (Théorème 1e) and Arthur–Clozel (Theorem B); §5.3, printed pp. 142–144, for the
  CM application at a conjugate pair of places.
- P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, 1984. Introduction §e (printed p. 35): conditions under which the trace formula
  is simple. Introduction §g (printed pp. 36–37): coefficients of square-integrable
  representations and their orthogonality for a fixed central character. B.1.e, Corollary (printed p. 81): the finiteness argument for Hecke
  classes. B.2.a (printed p. 83): traces of matching test functions.
