# Proof of the linear pair and radius distributions on left fixed tests

`heckeBiInvariant` proves [HeckeBiInvariantStatement](HeckeBiInvariant.md). The statement compares two groupings of the trace of a semi-finite family: by infinitesimal character and outside spherical character, as in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.3 (iii)–(v), and by the radius $t=\|\operatorname{Im}\nu\|$, as in Arthur, *The Endoscopic Classification of Representations*, §3.2, (3.2.3). The implemented proof is a formal deduction from the lemmas of the module `Langlands.Stabilization.Global.HeckeBiInvariant`, the hypotheses `AdelicTestTypesStatement` and `HeckeRegroupStatement` of the statement, and the definitions of `AdelicSpectrum.traceAt`, `AdelicSpectrum.trace`, `AdelicSpectrum.part` and `HeckeRegroup.piece`. It does not follow a printed argument.

Fix a semi-finite family $d$ on the spectrum $S$, spectral norms $N$, a complex submodule $W$ of functions on the adelic points and a map $e$ from $W$ to tests with $(e f)$`.val` $=f$.

## The linear forms

**Traces at one infinitesimal character.** For each infinitesimal character $\nu$, `finite_traceAt` (with `AdelicTestTypesStatement` and the field `finite_at_types` of `IsSemiFinite`) shows that for every test the terms $i\mapsto$ `S.infinitesimalPart d ν i * (S.rep i).character f` have finite support. So `linear_character_sum` gives a linear form $T_\nu$ on $W$ with $T_\nu(f)=\sum_i$ `S.infinitesimalPart d ν i * (S.rep i).character (e f)`, which is `S.traceAt d ν (e f)` by definition.

**Traces of the pair parts.** For each $V$, $\nu$ and outside character $c$ at $V$, `finite_part` gives the same finiteness for the coefficients `S.part d V ν c`. Then `linear_character_sum` gives a linear form $P_{V,\nu,c}$ with $P_{V,\nu,c}(f)=\sum_i$ `S.part d V ν c i * (S.rep i).character (e f)`, and `trace_part` identifies this sum with `S.trace (S.part d V ν c) (e f)`. This is the second conjunct of the statement.

**Shell pieces.** Let $t\in\mathbb R$ and $f\in W$. By `HeckeRegroupStatement`, applied with the hypotheses `AdelicUnitSumStatement` and `AdelicLevelSumStatement` of the statement to $S$, $N$, $d$ and the test $e f$, the norms $\nu\mapsto$ `‖S.traceAt d ν (e f)‖` are summable on `Shell N t`. Since ℂ is complete, the traces themselves are summable on the shell (`Summable.of_norm`), that is, $\nu\mapsto T_\nu(f)$ is summable on `Shell N t` for every $f$. So `linear_series` gives a linear form $L_t$ with $L_t(f)=\sum_{\nu\in\texttt{Shell N t}}T_\nu(f)$. Rewriting each $T_\nu(f)$ as a trace, this is `piece S N d t (e f)` by definition, the first conjunct of the statement.

The families $T$, $P$ and $L$ are chosen by `choose` (classical choice) from these existence statements.

## Left fixed tests

Let $V\supseteq$ `ram` and $f\in W$ with `LeftFixed K V (e f)`.

**Sum over outside characters.** For every $\nu$, `sum_parts` (with `AdelicTestTypesStatement`, `finite_at_types`, the inclusion $V\supseteq$ `ram` and left invariance of $e f$) shows that the traces `S.trace (S.part d V ν c) (e f)` have sum `S.traceAt d ν (e f)` over $c$. Since these traces are $P_{V,\nu,c}(f)$, `HasSum.congr_fun` gives the first assertion on left fixed tests. In particular $\sum_c P_{V,\nu,c}(f)=T_\nu(f)$ (`HasSum.tsum_eq`).

**Iterated sum on a shell.** By the shell summability above, $\nu\mapsto T_\nu(f)$ has sum $\sum_\nu T_\nu(f)$ on `Shell N t` (`Summable.hasSum`), and this sum equals $L_t(f)$. Replacing each $T_\nu(f)$ by the inner sum $\sum_c P_{V,\nu,c}(f)$ gives the asserted `HasSum` of the inner sums to $L_t(f)$.

**Unordered sum over pairs.** Suppose that the family of terms $(\nu,c)\mapsto P_{V,\nu,c}(f)$ on `Shell N t × K.Character V` is summable. By `Summable.tsum_prod` its sum equals the iterated sum $\sum_\nu\sum_c P_{V,\nu,c}(f)$, which is $L_t(f)$ by the previous step. So the family has sum $L_t(f)$ (`Summable.hasSum`).

## Hypotheses used

Of the hypotheses of the statement, `AdelicTestTypesStatement` enters through `finite_traceAt`, `finite_part` and `sum_parts`; `AdelicUnitSumStatement` and `AdelicLevelSumStatement` enter only as the hypotheses of `HeckeRegroupStatement`; and of `HeckeRegroupStatement` only the absolute summability of the traces on each shell is used. Of `IsSemiFinite`, the field `finite_at_types` is used directly, and the whole structure is passed to `HeckeRegroupStatement`. The instance `IsAffineHom G.X.hom` is needed by `sum_parts`.
