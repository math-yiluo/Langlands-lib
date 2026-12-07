# Whittaker functionals on exceptional representations in every residue characteristic

`KPExceptionalWhittakerExistenceStatement` states Corollary II.2.6 of Kazhdan and Patterson
(p. 127). Let `F` be a nonarchimedean local field containing a primitive `n`-th root of unity,
of any residue characteristic. Consider the parameter-`c` cover of `GL_R(F)` and let
`N = kpFreeDotOrbitImageCount R n c` be the number of Theorem I.3.5. Then, for an exceptional
representation `V₀(ω')`:

- if `N > 0`, the space of Whittaker functionals on `V₀(ω')` is nonzero;
- if `N = 1`, it has dimension `1`.

In Lean the rank is `R = r + 1`. The statement is the proposition
`Langlands.KazhdanPatterson.KPExceptionalWhittakerExistenceStatement`. It is not proved here.

## The statement

`KPExceptionalWhittakerExistenceAtCover σ H c hn hA hσ` is the assertion at one cover. It has
the data and quantifiers of `KPExceptionalWhittakerDimensionAtCover` in
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionStatement`:

- a cocycle `σ` on `GL_{r+1}(F)` whose restriction to the diagonal torus is `torusPairing H c`;
- every local splitting `D` and faithful coefficient character `ε`;
- every inducing datum `P` whose central character is exceptional (`IsKPExceptionalCharacter`);
- every lift `g` of the permutation matrix of `Fin.revPerm`;
- every Haar measure `μ` on the lifted inversion subgroup;
- every intertwiner `I` with `HasKPIntertwiningIntegral`;
- every nontrivial unitary additive character `ψ`.

As on the page of `KPExceptionalWhittakerDimensionStatement`, the image
`kpPrincipalSeriesIntertwinerImage hn I` realizes `V₀(ω')`, and `kpWhittakerFunctionals σ D hn ψ`
are the linear forms on it that transform by the standard character of `ψ` under the lifted
unipotent radical. The conclusion is the conjunction of two implications about their
`Module.rank ℂ`:

- `0 < kpFreeDotOrbitImageCount (r + 1) n c` implies that the rank is positive;
- `kpFreeDotOrbitImageCount (r + 1) n c = 1` implies that the rank is `1`.

`KPExceptionalWhittakerExistenceStatement` asserts this for the covers of Kazhdan and Patterson.
Its binders are those of `KPExceptionalWhittakerDimensionStatement`:

- a nonarchimedean local field `F` with a primitive `n`-th root of unity (`hζ`);
- the Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse as `H`;
- the Steinberg kernel data `hc` and `ψ`, with the defect premise that `ψ` sends each torus
  defect to the inverse of `H`;
- the cocycle `steinbergKPCocycle hc ψ n hn hA H c` with parameter `c`.

It omits the hypothesis `LocalField.residueNormalizedAbsoluteValue F (n : F) = 1` of that
statement.

## Relation to Kazhdan and Patterson

- **The field.** The corollary is printed for "a non-archimedean local field with
  `Card(μ_n(k)) = n`". The letter `k` denotes the global field elsewhere in the chapter; the only
  field in the corollary is `F`, and the condition is read as `F` containing the `n`-th roots of
  unity. This is the standing hypothesis `Card(μ_n(F)) = n` of the local theory in §0.1
  (printed p. 38, PDF p. 5). In Lean this is `hζ`. It implies `hn : (n : F) ≠ 0`, which the statement also takes
  because `steinbergKPCocycle` uses it.
- **New content.** When `|n|_F = 1`, both implications follow from
  `KPExceptionalWhittakerDimensionStatement` (Theorem I.3.5), which gives rank equal to `N`. A
  field with a primitive `n`-th root of unity has characteristic prime to `n`. So in positive
  characteristic `|n|_F = 1` always holds, and the statement says something new only for
  `p`-adic fields with `p ∣ n`.
- **Proof in the source.** Kazhdan and Patterson call the corollary an immediate consequence of
  Theorem II.2.5 (p. 122) and Theorem I.3.5. Theorem II.2.5 is global. Theorem II.2.2
  (p. 120) expresses the Whittaker coefficients of the residues `θ` through an element **c** of
  the space `U⁰(ω)`, a function on the covered adelic torus (pp. 118–119); this **c** is
  unrelated to the twisting parameter `c` of this page. Part (a) of Theorem II.2.5 says that
  **c** is not identically zero, so that the residues have a nonvanishing Whittaker
  coefficient, when the local Whittaker spaces are nonzero at all places with `|n|_v = 1`.
  Part (b) says that if those spaces are one-dimensional at all such
  places, they are one-dimensional at every place. Remark 3 after the corollary says that a
  purely local proof of part (a) is possible, and that the authors found none for part (b).
- **No converse.** Remark 2 after the corollary says that the dimension is not always `N`. The
  statement gives only the two implications. In particular it does not say that `N = 0` forces
  the space to vanish.
- **Rank one.** The statement includes `R = 1`, where the corollary holds. On `GL_1`, by the
  page of `KPExceptionalWhittakerUniquenessStatement`, `N = n / gcd(n, 2c)`. The unipotent
  radical is trivial, so the Whittaker functionals are all linear forms on the nonzero
  space `V₀(ω')`, and part (a) holds. If `N = 1` then `n ∣ 2c`. The commutator pairing
  `H(x, y)^{2c}` of the cover of `Fˣ` is then trivial, so the cover is abelian and its genuine
  irreducible representation `V₀(ω')` is one-dimensional. This gives part (b).
- **Additive character, inducing datum, measure.** As for Theorem I.3.5, the statement takes all
  of them. The page of `KPExceptionalWhittakerDimensionStatement` explains why the dimension
  does not depend on these choices.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
page − 33.

- §II.2, printed p. 127 (PDF p. 94): Corollary II.2.6, and Remarks 2 and 3 after it.
- §II.2, printed pp. 122–127 (PDF pp. 89–94): Theorem II.2.5 and its proof.
- §II.2, printed pp. 118–120 (PDF pp. 85–87): the space `U⁰(ω)` and Theorem II.2.2, with its
  element **c**.
- §0.1, printed p. 38 (PDF p. 5): the standing hypothesis `Card(μ_n(F)) = n`.
- §I.3, printed p. 79 (PDF p. 46): Theorem I.3.5, whose notation the corollary uses.
- §I.3, printed pp. 77–78 (PDF pp. 44–45): the lattice `Λ`, the vector `ρ` and the dot action
  that define `N`.
