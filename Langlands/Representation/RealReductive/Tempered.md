# Tempered representations and discrete series by \(L^p\) coefficients on \({}^0G\)

The module `Langlands.Representation.RealReductive.Tempered` defines temperedness and the
discrete series for a Hilbert representation of a linear real reductive group by the size of
its \(K\)-finite matrix coefficients on the group \({}^0G\). Throughout, `R : RealReductiveGroup 𝔸 G`
is a linear real reductive group, `π : HilbertRepresentation G` a jointly continuous
representation of \(G\) on a complex Hilbert space \(V\), and `μ` a measure on
\({}^0G=\) `R.zeroGroup`. As in `Langlands.Representation.RealReductive.IntegratedOperator`,
the measurable structure on `R.zeroGroup` is a variable `[MeasurableSpace R.zeroGroup]`
required to be the Borel σ-algebra of the subspace topology by `[BorelSpace R.zeroGroup]`.
The intended `μ` is a Haar measure of \({}^0G\); the definitions accept any measure, and
membership in \(L^p\) does not change when `μ` is multiplied by a positive constant.

## The definitions

Write \(K=\) `R.maximalCompact` and \(V_K\) for the submodule
`Langlands.Archimedean.kFiniteVectors (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact`
of \(V\): the vectors \(v\in V\) whose orbit \(\{\pi(k)v : k\in K\}\) spans a finite-dimensional
subspace (module `Langlands.Representation.Archimedean.StandardModule`).

- `IsUnitaryOnZeroGroup R π`: for every \(g\in{}^0G\) and all \(x,y\in V\),
  \(\langle\pi(g)x,\pi(g)y\rangle=\langle x,y\rangle\).
- `HasLpCoefficients R π μ p`, for \(p\in[0,\infty]\) (`ℝ≥0∞`): for all \(v,w\in V_K\) the
  coefficient
  \[
  {}^0G\to\mathbb C,\qquad g\mapsto\langle v,\pi(g)w\rangle
  \]
  is in `MemLp _ p μ`, that is, it is almost everywhere strongly measurable and its
  \(L^p(\mu)\) seminorm is finite.
- `IsTempered R π μ`: `IsUnitaryOnZeroGroup R π`, and `HasLpCoefficients R π μ (ENNReal.ofReal p)`
  for every real \(p>2\); equivalently the \(K\)-finite coefficients lie in
  \(L^{2+\varepsilon}({}^0G)\) for every \(\varepsilon>0\).
- `IsDiscreteSeries R π μ`: `IsUnitaryOnZeroGroup R π` and `HasLpCoefficients R π μ 2`.

Borel–Wallach 2000, 0.2.2 (printed pp. 2–3), take as coefficients of a Hilbert
representation the functions \(c_{v,w}(g)=(\pi(g)v,w)\), with \((\,,\,)\) the scalar product
on \(V\), and do not say there in which variable it is linear. The inner product of Mathlib is
conjugate-linear in its first variable and linear in its second. If \((\,,\,)\) is the same
Hermitian form taken linear in its first variable, then \((x,y)=\langle y,x\rangle\), so
\(\langle v,\pi(g)w\rangle=(\pi(g)w,v)=c_{w,v}(g)\). In either convention the two have the
same absolute value, so the \(L^p\) conditions are the same.

Irreducibility and admissibility are not part of the definitions; the predicates are made for
every Hilbert representation. If \(G\) is compact, then \({}^0G=G\), and every
representation unitary on \(G\) satisfies `IsDiscreteSeries` for a Haar measure, irreducible
or not, since its coefficients are continuous and bounded; an example is the sum of two copies
of the trivial representation of \(U(1)\).

## Sources and the choices made

**Temperedness.** Knapp 1986, §VII.11 (printed p. 198), calls a representation tempered if
its \(K\)-finite matrix coefficients satisfy \(|(\pi(g)\phi,\psi)|\le c_{\phi,\psi}\,\varphi_0^G(g)\),
with \(\varphi_0^G\) Harish-Chandra's spherical function \(\Xi\), and records as property (1)
that the \(K\)-finite matrix coefficients of a tempered representation are in
\(L^{2+\varepsilon}\) for every \(\varepsilon>0\). Theorem 8.53 (printed p. 260) gives, for an
irreducible admissible representation, the equivalence of (a) all \(K\)-finite matrix
coefficients in \(L^{2+\varepsilon}(G)\) for every \(\varepsilon>0\) and (d) each \(K\)-finite
matrix coefficient dominated by a multiple of \(\varphi_0^G\). `IsTempered` is the
\(L^{2+\varepsilon}\) form (a), on \({}^0G\), with unitarity on \({}^0G\). This module does
not define the \(\Xi\) form and does not state the equivalence.

**Discrete series.** Borel–Wallach 2000, 0.2.8 (printed p. 4), define the discrete series of
\(G\) as the irreducible unitary representations whose coefficients are square integrable
modulo the centre \(C(G)\): the central character is unitary, so the absolute values of the
coefficients are functions on \(G/C(G)\). Wallach 1988, 1.8.2 (printed p. 39), calls an
irreducible unitary representation with central character \(\chi\) square integrable modulo
the centre if some coefficient \(c_{v,w}\) with \(v,w\neq0\) is in \(L^2(G;\chi)\), integrated
over \(Z\backslash G\). Knapp 1986, Theorem 8.51 (printed p. 258), characterizes the
irreducible admissible representations all of whose \(K\)-finite matrix coefficients are in
\(L^2(G)\), and calls them the discrete series. `IsDiscreteSeries` asks for unitarity on
\({}^0G\) and square integrability on \({}^0G\) of the \(K\)-finite coefficients. This module
does not compare it with the definition of Borel–Wallach.

**The group \({}^0G\).** `R.zeroGroup` is the group of \(g\in G\) with \(\chi(g)^2=1\) for every
continuous homomorphism \(\chi:G\to\mathbb R^\times\) (Wallach 1988, 2.2.2, printed p. 48;
Borel–Wallach 2000, 0.1.6, printed p. 2, as \(\bigcap_\chi\ker|\chi|\)). By Wallach's Lemma in
2.2.2, when \(G\) acts trivially on the centre of its Lie algebra (Wallach's \(G=G^+\)),
\(G\) is the direct product of the standard split component \(S=\) `R.splitComponent` and \({}^0G\), so a function on
\({}^0G\) is a function on \(G/S\); `Langlands.Representation.RealReductive.SplitComponent`
does not prove this product decomposition. When the centre of \(G\) is not compact, the
absolute values of the coefficients of an irreducible unitary representation are invariant
under the centre and no non-zero coefficient is square integrable on \(G\); Borel–Wallach and
Wallach therefore integrate over \(G/C(G)\). The definitions here integrate over \({}^0G\)
and ask unitarity on \({}^0G\) only, so that they also apply when the representation is not
unitary on the split component. Twists \(g\mapsto\chi(g)\pi(g)\) by continuous characters
\(\chi:G\to\mathbb R_{>0}\), which are trivial on \({}^0G\) by its definition, do not change
the restriction to \({}^0G\) and keep all four properties. For \(G=GL_1(\mathbb R)\),
\({}^0G=\{\pm1\}\), and the character \(x\mapsto|x|\) is unitary on \({}^0G\) with bounded coefficients on a finite group, so it
satisfies `IsDiscreteSeries` and `IsTempered` for the counting measure, although it is not
unitary on \(G\).

**\(K\)-finite vectors.** Knapp states both conditions for \(K\)-finite matrix coefficients,
and the definitions follow him. The group \(K=\) `R.maximalCompact` lies in \({}^0G\):
it is compact (`RealReductiveGroup.isCompact_maximalCompact`, module
`Langlands.Representation.RealReductive.PolarFactors`), and a continuous
\(\chi:G\to\mathbb R^\times\) maps it onto a compact subgroup of \(\mathbb R^\times\), which is
contained in \(\{\pm1\}\) (Borel–Wallach 2000, 0.1.6: \({}^0G\) contains all compact subgroups
of \(G\); Wallach 1988, 2.2.2). So \(V_K\) depends only on the restriction of \(\pi\) to
\({}^0G\), as do all four predicates. This module does not state the inclusion
\(K\subseteq{}^0G\).

## Comparison with the similitude definitions

The module `Langlands.Shimura.PEL.HarrisKottwitzRealTests` defines, for the real points of the
Harris similitude group, `Langlands.Shimura.KottwitzReal.RealRepresentation.IsUnitaryOnNormOne`,
`HasLpCoefficients`, `IsTempered` and `IsDiscreteSeries`. The bodies have the same form as
here: unitarity on a subgroup, the coefficient \(g\mapsto\langle x,\pi(g)y\rangle\) on that
subgroup in `MemLp`, the exponent \(2\) for discrete series and every real \(p>2\) (through
`ENNReal.ofReal`) for tempered representations. They differ in three ways:

- the subgroup there is the slice `normOne σ` (\(|\nu|=1\) for the similitude multiplier
  \(\nu\)) with its Borel instance `normOneMeasurableSpace`; here it is \({}^0G\);
- the vectors there are those of `P.finitePart`, the \(K_\infty\)-finite vectors for
  `D.archimedeanCentralizer C`; here they are the \(K\)-finite vectors for
  `R.maximalCompact`;
- `RealRepresentation` bundles irreducibility, admissibility and a \((\mathfrak g,K_\infty)\)-module
  structure, while `HilbertRepresentation` carries only the continuous action.

This module does not identify `normOne σ` with \({}^0G\) for the similitude group or compare
the two spaces of finite vectors. The proof of `isTempered_of_isDiscreteSeries` below follows
that of `Langlands.Shimura.KottwitzReal.RealRepresentation.isTempered_of_isDiscreteSeries`
(module `Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace`).

## The lemmas

- `continuous_coefficient R π v w`: \(g\mapsto\langle v,\pi(g)w\rangle\) is continuous on
  \({}^0G\). The orbit \(g\mapsto\pi(g)w\) is continuous by joint continuity of the action
  (`π.continuous_action`) composed with the inclusion of \({}^0G\), and the inner product is
  continuous.
- `IsUnitaryOnZeroGroup.norm_action`: \(\|\pi(g)x\|=\|x\|\) for \(g\in{}^0G\), from
  \(\|y\|=\sqrt{\operatorname{Re}\langle y,y\rangle}\) (`norm_eq_sqrt_re_inner`).
- `IsUnitaryOnZeroGroup.norm_coefficient_le`: \(|\langle v,\pi(g)w\rangle|\le\|v\|\,\|w\|\)
  for \(g\in{}^0G\), by Cauchy–Schwarz (`norm_inner_le_norm`) and `norm_action`.
- `HasLpCoefficients.of_two`: for a representation unitary on \({}^0G\),
  `HasLpCoefficients R π μ 2` implies `HasLpCoefficients R π μ (ENNReal.ofReal p)` for every
  real \(p\ge2\). This is \(L^2\cap L^\infty\subseteq L^p\): with \(|f|\le b=\|v\|\,\|w\|\),
  \(|f|^p\le b^{\,p-2}|f|^2\) pointwise, so \(\int|f|^p\,d\mu\le b^{\,p-2}\int|f|^2\,d\mu<\infty\);
  measurability is that of the \(L^2\) coefficient. The private lemma
  `memLp_ofReal_of_memLp_two_of_norm_le` carries out this estimate for any bounded function
  in \(L^2\) of any measure.
- `isTempered_of_isDiscreteSeries`: `IsDiscreteSeries R π μ` implies `IsTempered R π μ`, by
  `HasLpCoefficients.of_two` for each \(p>2\).

## Sources

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton Mathematical Series 36, Princeton University Press, 1986: §VII.11, printed
  p. 198 (PDF p. 212), the definition of tempered representations and property (1);
  §VIII.14, Theorem 8.51, printed p. 258 (PDF p. 272), and Theorem 8.53, printed p. 260
  (PDF p. 274). Source ID `knapp-1986-representation-theory-semisimple-groups`, PDF SHA-256
  `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed., AMS, 2000: 0.1.6, printed p. 2 (\({}^0G\)); 0.2.2, printed
  pp. 2–3 (coefficients); 0.2.8, printed p. 4 (discrete series) (PDF pp. 21–23). Source ID
  `borel-wallach-2000-continuous-cohomology-2nd-ed`, PDF SHA-256
  `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988: 1.8.2, printed p. 39
  (square integrable modulo the centre with central character); 2.2.2, printed p. 48
  (\({}^0G\), the Lemma \(S\times{}^0G^+\cong G^+\), and \(K\subseteq{}^0G\)) (PDF pp. 59
  and 68). Source ID `wallach-1988-real-reductive-groups-i`, PDF SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
