# Uniform temperedness on the elliptic regular set

`Langlands.RealReductive.EllipticOrbitalTemperedStatement R` is a statement
about a real reductive group of inner type. Fix Iwasawa coordinates `d`
and Haar measure `μ` on `⁰G`. There is a finite list of mixed invariant
derivatives and real exponents defining Schwartz seminorms `pᵢ` such that
for each compact set `C` of elliptic regular elements of `⁰G` there is a
finite nonnegative constant `B` with

\[
 \int_{{}^0G} f(x^{-1}yx)\,d\mu(x) \le B\sum_i p_i(f)
 \quad(y\in C).
\]

The tests are nonnegative real functions of compact support whose complex
values belong to `schwartzSpace d`. The left side is a nonnegative extended
integral. The seminorms are `schwartzDerivativeSeminorm`, using the full
group's spherical function and Cartan length restricted to `⁰G`. The list
is chosen before `C`. Thus a single exponent can dominate its exponents
when applying positive smooth majorants of the spherical weight.

## Derivation and scope

The source is Harish-Chandra, *Harmonic analysis on real reductive groups I.
The theory of the constant term* (1975), §3, printed pp. 105–107 and §17,
Theorem 1 and the compact case of its proof, printed pp. 145–146
(`harish-chandra-1975-harmonic-analysis-real-reductive-i`, SHA-256
`135a711b1e10b1db981fbfbb9fdc093f6a2ecf89797a93562ceb543bf9d03d5e`).
This is a derived formulation. The following explains the mathematical
passage that a proof must justify or replace.

* In the class of §3, the corollary to Lemma 3 applies the hypotheses to
  `⁰G`. For the linear groups here the relevant comparisons are reductivity
  and inner adjoint action, finite centre of the connected linear semisimple
  derived subgroup and finitely many components by the compact factor in
  the Cartan decomposition. The split component is central, so passage to
  `⁰G` removes a central summand of the Lie algebra. The restricted roots
  vanish on that summand. This explains the choice of restricted spherical
  function and the use of an equivalent Euclidean norm for the length.
* For a compact Cartan subgroup the split part is trivial. On p. 145 the
  integral in the normalized invariant integral therefore runs over the
  entire group. Inversion of the conjugator preserves Haar measure by
  unimodularity. The continuity in Theorem 1 bounds the supremum of the
  normalized integral by a constant times a finite sum of defining
  Schwartz seminorms. Mixed derivatives along words suffice by linearity
  and expansion of enveloping algebra elements in products of Lie algebra
  elements.
* Every elliptic regular element is conjugate to a regular point of a
  compact Cartan subgroup. The compact Cartan subalgebras are conjugate
  under the maximal compact after placement in its Lie algebra. This
  permits one list of seminorms. The absolute normalizing factor on that
  Cartan is the square root of the absolute Weyl discriminant, since the
  root factors pair by complex conjugation. Its value is invariant under
  conjugacy and has a positive minimum on a nonempty compact regular set.
  Dividing the bound by this minimum gives the asserted dependence on `C`.

The module states the estimate. It supplies neither the transfer nor the
proof of Harish-Chandra's theorem.
