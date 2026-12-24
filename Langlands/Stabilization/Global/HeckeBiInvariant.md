# Spherical decomposition for tests fixed on the left

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.3 (iii)–(v), pp. 1207–1208, describe semi-finiteness and the trace summed by infinitesimal character. For Arthur, *The Endoscopic Classification of Representations*, §3.2, (3.2.3), pp. 134–135, one needs the radius $t=\|\operatorname{Im}\nu\|$. `HeckeBiInvariantStatement` is a derived comparison of the two ways of grouping the trace, applicable in particular to level tests on which the spherical algebra acts.

## The test and the pair

Use a semi-finite coefficient family $d$ on an `AdelicSpectrum` $S$. The spectral inputs `AdelicTestTypesStatement`, `AdelicUnitSumStatement` and `AdelicLevelSumStatement` are from the stabilization of the twisted trace formula. The last two enter through `HeckeRegroupStatement`, which gives absolute summability in $\nu$ on each shell. The character uses the integrated operator for left Haar measure composed with the operator of the rational origin on the test-generated space. The spherical character acts on the fixed vectors for the given compact open outside $V$, in the `LevelHeckeAlgebra` normalization.

`LeftFixed` requires $f(kx)=f(x)$ for this outside compact. The test may have support on several double cosets outside $V$. In `fixed_integrated`, translating the scalar integrals by $k$ and separating by the continuous dual proves that the image of the integrated operator consists of fixed vectors. A nonzero character therefore forces an unramified representation. Its spherical label exists by the spectrum data when $V$ contains the ramification set. In `unique_label` two labels agree by comparing their action on a nonzero fixed vector.

`trace_part` reduces the trace of a pair $(\nu,c)$ to its single infinitesimal character. At fixed $\nu$ the terms contributing to `traceAt` are supported among the constituents visible on the compact types of the test. This gives a finite set by `FiniteAtTypes`, also valid for every restriction to $c$. Each nonzero term occurs for exactly one $c$, so `sum_parts` sums the pair traces over $c$ to `traceAt`. This argument needs no common unramified level for all the constituents of $d$.

## Linear distributions and summation order

Take any complex submodule $W$ of functions whose elements give adelic tests with the same underlying functions. The statement asks for linear forms $L_t$ and $P_{V,\nu,c}$ on $W$ given respectively by `piece S N d t` and `S.trace (S.part d V ν c)`. The auxiliary lemmas prove linearity for single characters by the weak integral and the finite-rank trace, for pointwise finite character sums, and for pointwise summable series of linear forms.

For every left fixed test at an admissible level, summing $P_{V,\nu,c}$ first over $c$ and then over $\nu$ on the shell gives $L_t$. An unordered sum over all pairs on the shell is asserted under the additional hypothesis of summability of that family.
