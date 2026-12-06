# Uniqueness of the Whittaker functional on an exceptional representation

`KPExceptionalWhittakerUniquenessStatement` states Corollary I.3.6 of Kazhdan and Patterson
(p. 79) for covers of rank at least `2`. Let `F` be a nonarchimedean local field containing a
primitive `n`-th root of unity, with residue characteristic not dividing `n`. Consider the
parameter-`c` cover of `GL_R(F)`, `R ≥ 2`. The space of Whittaker functionals on an exceptional
representation `V₀(ω')` is one dimensional exactly when

- `R = n − 1` and `2(c + 1) ≡ 0 (mod n)`, or
- `R = n`.

In Lean the rank is `R = r + 1` with `0 < r`. The first condition reads `r + 2 = n` and
`(n : ℤ) ∣ 2 * (c + 1)`, and the second reads `r + 1 = n`.

## The statement

`KPExceptionalWhittakerUniqueAtCover σ H c hn hA hσ` is the assertion at one cover. It has the
data and quantifiers of `KPExceptionalWhittakerDimensionAtCover` in
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionStatement`:

- a cocycle `σ` on `GL_{r+1}(F)` whose restriction to the diagonal torus is `torusPairing H c`;
- every local splitting `D` and faithful coefficient character `ε`;
- every inducing datum `P` whose central character is exceptional (`IsKPExceptionalCharacter`);
- every lift `g` of the permutation matrix of `Fin.revPerm`;
- every Haar measure `μ` on the lifted inversion subgroup;
- every intertwiner `I` with `HasKPIntertwiningIntegral`;
- every nontrivial unitary additive character `ψ`.

Its conclusion is that `Module.rank ℂ` of `kpWhittakerFunctionals σ D hn ψ` on
`kpPrincipalSeriesIntertwinerImage hn I` equals `1` if and only if
`(r + 2 = n ∧ (n : ℤ) ∣ 2 * (c + 1)) ∨ r + 1 = n`. As on the page of
`KPExceptionalWhittakerDimensionStatement`, the image of `I` realizes `V₀(ω')`. The
functionals are the linear forms transforming by the standard character of `ψ` under the lifted
unipotent radical.

`KPExceptionalWhittakerUniquenessStatement` asserts this for the covers of Kazhdan and
Patterson. Its binders are those of `KPExceptionalWhittakerDimensionStatement`:

- the Hilbert symbol or its inverse;
- the Steinberg kernel data;
- `steinbergKPCocycle` with parameter `c`;
- `|n|_F = 1`, written `LocalField.residueNormalizedAbsoluteValue F (n : F) = 1`.

It adds the hypothesis `0 < r`.

## Relation to Kazhdan and Patterson

- **Rank at least 2.** The corollary as printed does not exclude `R = 1`, and for `R = 1` it is
  false. For `GL_1` there are no roots, so every `ω` is exceptional. The longest Weyl element is
  the identity, so `V₀(ω')` is the whole principal series. The unipotent radical is trivial, so
  the Whittaker functionals are all linear forms on that finite-dimensional space. By Lemma
  I.3.2 (`KPWhittakerDimensionStatement`) their number is the index of a maximal abelian
  subgroup of the covered `Fˣ`. On `GL_1` the cocycle is `H(x, y)^c`, so the commutator pairing
  is `H(x, y)^{2c}`. This is a nondegenerate pairing of order `m = n / gcd(n, 2c)` on
  `Fˣ/(Fˣ)^m`, a group of order `m²`, so the index is `m`. Hence the dimension is
  `n / gcd(n, 2c)`, which is `1` whenever `n ∣ 2c`. For `n ≥ 3`, for instance `n = 3` and `c = 0`,
  neither `1 = n − 1` nor `1 = n` holds. The statement therefore assumes `R ≥ 2`. For `R ≥ 2` the
  derivation below confirms the printed condition.
- **The hypothesis `|n|_F = 1`.** The corollary is stated "with the above notations", that is,
  under the hypothesis `|n|_F = 1` of Theorem I.3.5, and the statement keeps this hypothesis: it
  is the equivalence for `|n|_F = 1`. Remark 2 after the corollary says that the hypothesis is not
  needed and refers to Corollary II.2.6. What Corollary II.2.6 states (p. 127), for every
  nonarchimedean local field containing the `n`-th roots of unity and with the notation of
  Theorem I.3.5, is less: (a) if `N > 0` then the space of Whittaker functionals is nonzero, and
  (b) if `N = 1` then it has dimension `1`. Part (b) gives the sufficiency of the printed
  condition without `|n|_F = 1`; Corollary II.2.6 does not state the converse in that
  generality. Remark 2 after Corollary II.2.6 notes that the dimension is not always `N`.
- **Additive character, inducing datum, measure.** As for Theorem I.3.5, the statement takes all
  of them. The page of `KPExceptionalWhittakerDimensionStatement` explains why the dimension
  does not depend on these choices.

## Derivation from Theorem I.3.5

Kazhdan and Patterson leave the corollary to the reader as a combinatorial exercise given
Theorem I.3.5. Here is the exercise. Let `N = kpFreeDotOrbitImageCount R n c` be the number of
Theorem I.3.5 for rank `R`, as defined in
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionStatement`. Then

`N = binom(n, R) / gcd(n, R − 1 + 2Rc)`,

and `N = 0` for `R > n`.

1. Put `y = m − ρ`. Then `w[m] − ρ = w(y)`, so the dot action becomes the permutation action
   `w(y)_i = y_{w⁻¹(i)}`. Hence `m` is free modulo `n` exactly when the coordinates of `y` are
   pairwise distinct modulo `n`. There are `n!/(n − R)!` such classes `y ∈ (ℤ/nℤ)^R`.
2. Let `C = Λ/nℤ^R`, the group of constant vectors `(a, …, a)` with
   `a(R − 1 + 2Rc) ≡ 0 (mod n)`. It has `d = gcd(n, R − 1 + 2Rc)` elements. Two free vectors
   `x`, `y` are related by `KPDotOrbitImageRel` exactly when `y − ρ ≡ w(x − ρ) + a (mod n)` for
   some `w` and some `a ∈ C`. So `N` is the number of orbits of `S_R × C` on the set of step 1.
3. This action is free. Suppose `w(y) ≡ y + (a, …, a)` with `a ∈ C`. Along a cycle of `w`
   of length `L` this gives `La ≡ 0`. So the order `e` of `a` modulo `n` divides every cycle
   length and hence `R`. Also `e` divides `R − 1 + 2Rc`, so `e = 1`. Then `w` fixes `y`, whose
   coordinates are distinct, so `w = 1`.
4. Hence `N = n! / ((n − R)! · R! · d) = binom(n, R)/d`.

For `R = n`, `d = gcd(n, −1 + 2nc) = 1`, so `N = 1`. For `R = n − 1`,
`d = gcd(n, n − 2 + 2(n − 1)c) = gcd(n, 2(c + 1))`. So `N = n/d`, which is `1` exactly when
`n ∣ 2(c + 1)`. For `2 ≤ R ≤ n − 2`, `n ≥ 4` and `binom(n, R) ≥ n(n − 1)/2 > n ≥ d`, so `N > 1`.
For `R > n`, `N = 0`. This proves that for `R ≥ 2`, `N = 1` exactly under the condition of the
corollary. For `R = 1` the formula gives `N = n / gcd(n, 2c)`, in agreement with the
computation above.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
page − 33.

- §I.3, printed p. 79 (PDF p. 46): Theorem I.3.5, Corollary I.3.6, Remark 2 (which says that
  the hypothesis `|n|_F = 1` is not needed for the corollary and refers to Corollary II.2.6),
  and the statement that the corollary is a combinatorial exercise.
- §II.2, printed p. 127 (PDF p. 94): Corollary II.2.6, for every nonarchimedean local field
  containing the `n`-th roots of unity: `N > 0` implies a nonzero space of Whittaker
  functionals, and `N = 1` implies dimension `1`; Remark 2 there, that the dimension is not
  always `N`.
- §I.3, printed pp. 77–78 (PDF pp. 44–45): the lattice `Λ`, the vector `ρ` and the dot action.
- §I.3, printed p. 75 (PDF p. 42): Lemma I.3.2, used for `GL_1`.
