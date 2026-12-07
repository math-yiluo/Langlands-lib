# Equivariance of the normalized long intertwining limit at an exceptional point

Kazhdan–Patterson, *Metaplectic forms* (Publ. Math. IHÉS 59, 1984),
§II.1, p. 114, observe that the constant term along the Borel subgroup of
the residue \(\theta(\cdot, \omega, f_0)\) at an exceptional point
\(\omega\) is the normalized long intertwining operator
\(\tilde I_{w_0}(f_0, \omega)\). Theorem II.2.1 (§II.2, p. 118) then
compares the map \(f_0 \mapsto \theta(\cdot, f_0)\) with
\(f_0 \mapsto \tilde I_{w_0}(f_0, \omega)\): the two maps intertwine the
right translations, and they have the same kernel. The statement
`KPExceptionalGlobalKernelProperties`
(`Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelStatement`)
lists these assertions.

This module shows that the constant term identity carries the
equivariance of the residues over to \(\tilde I\), and that it gives one
direction of the kernel comparison. Residues are equivariant if the
normalized limits of the continued Eisenstein series are equivariant
(`KPEisensteinLimitEquivarianceProperties`) and the normalized series is
holomorphic at \(0\) (the hypothesis of
`IsKPExceptionalResidue.rightTranslation_eq_of_limitEquivariance`). The
last theorem gets this holomorphy from two statements: the principle of
the constant term (`KPEisensteinConstantTermPrincipleStatement`) and the
holomorphy of the normalized constant term at exceptional points
(`KPExceptionalConstantTermHolomorphyProperties`). The module does not
prove these three statements. Its theorems take them as hypotheses.

The converse kernel direction, \(\tilde I f = 0 \Rightarrow \theta f = 0\),
is not treated here.

## The statements

Notation. Write \(R(h)\) for the right translation
`Whittaker.rightTranslation ℂ E h`, \((R(h)\varphi)(x) = \varphi(xh)\).
Write \(\mathcal F_0(\omega)\) for the sections
`kpEisensteinSections D c σ hOpen hπ hA hσ ω`, and \(\mathrm{CT}\) for the
Borel constant term `borelConstantTerm` along the unipotent lifts
`kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`, for the topology
`D.adelicTopology`.

**`borelConstantTerm_comparison_of_rightTranslation`.** Let `U` be a
family of unipotent lifts for `p : E →* AdelicGL K r`, with
`𝔸_K / K` compact, and let `S` be a set of functions `E → ℂ` stable under
every \(R(h)\). Let \(\theta, \tilde I\) be maps on functions `E → ℂ` with
\(\theta(R(h) f) = R(h)\,\theta(f)\) for \(f \in S\) and all \(h\), and
\(\mathrm{CT}(\theta f) = \tilde I f\) for \(f \in S\). Then for every
\(f \in S\):

- \(\tilde I(R(h) f) = R(h)\,\tilde I(f)\) for every \(h \in E\);
- \(\theta f = 0\) implies \(\tilde I f = 0\).

**`IsKPExceptionalResidue.longResidue_rightTranslation_of_limitEquivariance`.**
The data are a restricted-product cover `D` of `GL_r(𝔸_K)` with
coefficients killed by `n`, the lift `σ` of the rational points, and
`ε`. The hypotheses are:

- the normalized limits of the continued Eisenstein series are
  equivariant (`KPEisensteinLimitEquivarianceProperties D c hOpen hπ hA σ hσ ε`);
- `ω` is an Eisenstein character with real exponent `l`, and it is
  exceptional (`IsKPAdelicExceptionalCharacter`);
- every `Λ i j` with `i < j` is meromorphic on `ℂ`;
- `Eis` and the open set `U` satisfy the defining properties of the
  continued Eisenstein series (the series of the flat family in the
  dominant range, meromorphic in `ν` with domain of holomorphy `U`);
- `C` is holomorphic at `0` and agrees near `0` with
  \(\bigl(\prod_{i<j} \Lambda_{ij}(n(\nu_i - \nu_j))\bigr)^{-1}\)
  wherever every factor is holomorphic;
- for every section `f` and every `g`, \(C(\nu)\,\mathrm{Eis}(\nu, f)(g)\)
  agrees on `U` near `0` with a function holomorphic at `0`;
- `θ` is a residue of `Eis` (`IsKPExceptionalResidue D 𝓕₀(ω) Λ Eis U θ`);
- `Ĩ` is any map with \(\mathrm{CT}(\theta f) = \tilde I f\) for every
  \(f \in \mathcal F_0(\omega)\).

Then for every \(f \in \mathcal F_0(\omega)\), \(\tilde I\) commutes with
every \(R(h)\) at \(f\), and \(\theta f = 0\) implies \(\tilde I f = 0\).

**`IsKPExceptionalResidue.rightTranslation_eq_of_constantTermPrinciple`.**
Assume `A` is finite and `𝔸_K / K` is compact. The hypotheses are:

- `KPEisensteinConstantTermPrincipleStatement` (at the universes of `K`
  and `A`);
- `KPExceptionalConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε`;
- `KPEisensteinLimitEquivarianceProperties D c hOpen hπ hA σ hσ ε`;
- `ω` is an exceptional Eisenstein character with real exponent `l`,
  with root characters `χ i j` and their completed L-functions `Λ i j`;
- `Eis` and `U` satisfy the defining properties of the continued
  Eisenstein series;
- `θ` is a residue of `Eis`.

Then \(\theta(R(h) f) = R(h)\,\theta(f)\) for every section `f` and every
`h` in the cover.

**`IsKPExceptionalResidue.longResidue_rightTranslation_of_constantTermPrinciple`.**
Under the hypotheses of the previous theorem, let `Ĩ` be any map with
\(\mathrm{CT}(\theta f) = \tilde I f\) on \(\mathcal F_0(\omega)\). Then for
every section `f`, \(\tilde I(R(h) f) = R(h)\,\tilde I(f)\) for all `h`,
and \(\theta f = 0\) implies \(\tilde I f = 0\).

**`KPExceptionalLongResidueEquivariance`** (with
`kpExceptionalLongResidueEquivariance`, its proof) packages the previous
theorem as one proposition for the cover given by `D`. It takes `A`
finite and the three statements as premises. It then quantifies over `ω`,
`l`, `χ`, `Λ`, `Eis`, `U`, the residue `θ` and the map `Ĩ` with the
constant term identity on the sections. Its conclusion holds for every
section `f`.

For a residue `θ` of `Eis`, a residue `Ĩ` of the intertwining family
`Iw` and a section `f`, `KPExceptionalGlobalKernelProperties` asserts
three things: the constant term identity \(\mathrm{CT}(\theta f) = \tilde I f\),
the equivariance of `Ĩ` at `f`, and
\(\theta f = 0 \Leftrightarrow \tilde I f = 0\). The last theorem derives
the equivariance and the implication \(\theta f = 0 \Rightarrow \tilde I f = 0\)
from the constant term identity for all sections. Its hypotheses do not
mention `Iw`: they apply to any `Ĩ` satisfying the constant term
identity.

## Proof

*Generic comparison.* Take \(f \in S\) and \(h\). Then \(R(h) f \in S\), so
\(\tilde I(R(h) f) = \mathrm{CT}(\theta(R(h) f)) = \mathrm{CT}(R(h)\,\theta f)
= R(h)\,\mathrm{CT}(\theta f) = R(h)\,\tilde I f\). The third equality is
`borelConstantTerm_rightTranslation`. If \(\theta f = 0\), then
\(\tilde I f = \mathrm{CT}(0) = 0\) by `borelConstantTerm_zero`.

*Via limit equivariance.* The sections are stable under right translation
(`rightTranslation_mem_kpEisensteinSections`). The equivariance of `θ` on
the sections is
`IsKPExceptionalResidue.rightTranslation_eq_of_limitEquivariance`, applied
to `f` and its translate `R(h) f`, which is again a section. The generic
comparison finishes the proof.

*Via the principle of the constant term.* The normalizing factor `C` comes
from `IsKPAdelicExceptionalCharacter.exists_analyticAt_normalizingFactor`.
The meromorphy of each `Λ i j` on `ℂ` is the first clause of
`HeckeCharacter.IsCompletedLFunction`. For a section `f`,
`KPExceptionalConstantTermHolomorphyProperties` gives one neighbourhood
`W` of `0` such that for every `g`, \(C(\nu)\,\mathrm{CT}(\mathrm{Eis}(\nu, f))(g)\)
agrees on `W ∩ U` with a function holomorphic on `W`. This is the
hypothesis of the principle of the constant term at \(\nu_0 = 0\) with
\(a = C\) and \(q = 1\). The principle gives a neighbourhood `W'` of `0`
and `H` with \(\nu \mapsto H(\nu)(g)\) complex differentiable on `W'` and
\(C(\nu)\,\mathrm{Eis}(\nu, f)(g) = H(\nu)(g)\) on `W' ∩ U`. The function
\(\nu \mapsto H(\nu)(g)\) is complex differentiable on the interior of
`W'`, an open set containing `0`. So it is analytic at `0`, by
`Langlands.Analysis.SeveralComplex.analyticAt_of_differentiableOn`. This
is the holomorphy hypothesis of
`IsKPExceptionalResidue.rightTranslation_eq_of_limitEquivariance`, which
gives the equivariance of `θ`. The last theorem then applies the generic
comparison as before.
