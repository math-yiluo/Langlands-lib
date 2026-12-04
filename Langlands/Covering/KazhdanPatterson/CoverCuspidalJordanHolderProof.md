# Jordan–Hölder factors of induction from associated cuspidal data

The theorem `Langlands.KazhdanPatterson.kpLeviCuspidalJordanHolder` proves
`KPLeviCuspidalJordanHolderStatement.{u}`. In each covered standard Levi of
\(\mathrm{GL}_r(F)\), normalized induction from associated irreducible cuspidal
data gives finite composition series with the same factors up to isomorphism,
counted with multiplicity. See [the statement](CoverCuspidalJordanHolderStatement.md).

The proof applies `kpLeviCuspidalJordanHolder_of_inputs` to the theorems on
covered parabolic geometry, induction and Jacquet restriction in stages, basic
cuspidal theory, and the cuspidal geometric lemma. The reduction counts the
Jacquet factors in the case of one additional simple root. Exactness and
Frobenius reciprocity allow the count and the two nonzero intertwiners to
identify the composition factors. In the general case, adjacent block swaps
decrease the number of reversed coordinate pairs from different blocks. Induction
in stages carries each comparison to the ambient covered Levi. See
[the reduction](CoverJordanHolderReduction.md).

This is the implication (i) ⇒ (iii) of Bernstein and Zelevinsky's Theorem 2.9,
using the argument in §§2.14–2.17, printed pp. 449–450 of *Induced representations
of reductive p-adic groups. I*, Ann. Sci. ENS 10 (1977), 441–472. The extension to
covered groups uses the geometric lemma and conjugation by lifted permutations
as in Kaplan and Szpruch, *A note on the representation theory of central
extensions of reductive p-adic groups*, Comm. Algebra 51 (2023), §3, printed p. 4369.
