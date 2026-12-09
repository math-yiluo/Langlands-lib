# The residues at the exceptional points from three analytic inputs

This module derives `KPExceptionalResidueStatement`, the existence and
automorphy of the residues \(\theta(g, f_0)\) of Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, p. 113) at the
exceptional points, from three statements of the Library:

- `KPEisensteinLimitEquivarianceStatement`: holomorphic normalizations of the
  continued Eisenstein series at a point of the open positive chamber are
  intertwining maps;
- `KPExceptionalConstantTermHolomorphyStatement`: at an exceptional point,
  the Borel constant term of the continued Eisenstein series, multiplied by
  \(C(\nu) = \bigl(\prod_{i<j}\Lambda_{ij}(n(\nu_i-\nu_j))\bigr)^{-1}\), is
  holomorphic near \(0\), on a neighbourhood that does not depend on \(g\);
- `KPEisensteinConstantTermPrincipleStatement`: Langlands' principle of the
  constant term for these Eisenstein series.

## Results

- `kpExceptionalResidueStatement_of_inputs` takes proofs of the three
  statements and proves `KPExceptionalResidueStatement`.
- `KPExceptionalResidueFromInputs` is the proposition
  ```
  KPEisensteinLimitEquivarianceStatement →
  KPExceptionalConstantTermHolomorphyStatement →
  KPEisensteinConstantTermPrincipleStatement →
  KPExceptionalResidueStatement
  ```
  (all in one universe `u`), and `kpExceptionalResidueFromInputs` proves it
  by `kpExceptionalResidueStatement_of_inputs`.

The module proves none of the three inputs. Once they are proved,
`KPExceptionalResidueStatement` is `kpExceptionalResidueFromInputs` applied to
the three proofs.

## Provenance

The proposition `KPExceptionalResidueFromInputs` is derived; no source states
it. Kazhdan and Patterson (§II.1, p. 113) take for granted that the normalized
limit \(\theta(g, f_0)\) at an exceptional point exists, and on p. 118 they use
that it is a smooth form on which right translation acts through \(f_0\). The
proposition records that these properties follow from three results they use
in §II.1:

- the continuation of the Eisenstein series as a function that intertwines
  right translations (Theorem II.1.3, p. 111), stated for normalized limits as
  `KPEisensteinLimitEquivarianceStatement`;
- the constant term computed from Proposition II.1.2 (p. 110), with the Weyl
  terms near an exceptional point as on p. 114, stated as
  `KPExceptionalConstantTermHolomorphyStatement`;
- the principle of the constant term, which they use on p. 112 and on
  pp. 113–114, stated as `KPEisensteinConstantTermPrincipleStatement`.

Each of the three Library statements gives its own provenance on its page.

## Proof of `kpExceptionalResidueStatement_of_inputs`

Fix the data of `KPExceptionalResidueStatement` and an exceptional
quasicharacter \(\omega\), with the root characters \(\chi_{ij}\), their
completed \(L\)-functions \(\Lambda_{ij}\), and the continued Eisenstein series
`Eis` holomorphic on \(U\). The adele quotient \(\mathbb A_K/K\) is compact
(`Langlands.Global.compactSpace_adeleQuotient`), as the constant-term
statement and the principle require.

`kpExceptionalResidue_of_holomorphicNormalization` reduces the two clauses
for \(\omega\) to the equivariance properties, which the equivariance
statement gives for the Hilbert-symbol cover, and to a holomorphic
normalization. For the normalization, let \(C\) be holomorphic at \(0\) and
equal near \(0\) to the product above wherever every factor is holomorphic,
and let \(f\) be a section:

- the constant-term statement gives a neighbourhood \(W\) of \(0\) and, for
  every \(g\), a function holomorphic on \(W\) that equals
  \(C(\nu)\) times the Borel constant term of \(\mathrm{Eis}(\nu, f)\) at
  \(g\) on \(W \cap U\);
- the principle, applied at \(\nu_0 = 0\) with numerator \(C\) and
  denominator the constant function \(1\), turns this into a neighbourhood of
  \(0\) and a family \(H(\nu)\) holomorphic in \(\nu\) with
  \(C(\nu)\,\mathrm{Eis}(\nu, f) = H(\nu)\) on that neighbourhood intersected
  with \(U\), every \(H(\nu)\) being a smooth metaplectic form
  (`IsKPSmoothMetaplecticForm`). Division by \(1\) is removed with `div_one`.

The coefficient group \(\mu_n(K)\) of the cover is finite, which the
principle requires.
