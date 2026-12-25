# Proof of the main ordinary trace across admissible levels

`heckeFibre` proves [HeckeFibreStatement](HeckeFibre.md). This is the preliminary comparison of Arthur, *The Endoscopic Classification of Representations*, pp. 144–145, (3.3.15) and the following expansion, and pp. 151–152, (3.4.13)–(3.4.14), and of Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 92–94 and 97–98. The proof applies the named hypotheses and the Library theorems `HeckeDiscrete.operator_traceClass` and `HeckeDiscrete.mult_pos`. It uses the uniqueness of the global trace twice, and otherwise unfolds definitions and rewrites with `add_sub_cancel_left`, `add_zero` and `LinearMap.ext`. It uses no exhaustion by linear parameters and no packet classification.

## Expansions chosen once

`HeckeCorollaryStatement`, applied to the level, descent, term, sum and comparison statements and to the parameter `P`, gives three conclusions. The first says that every radius \(t(\psi)\) is nonnegative. The third, applied on the stage \(X\) to the system `B` with `B.Stabilizes I R L`, gives one triple \(C, R', C'\) with `B.Expansions I R L C R' C'` and `B.Specializes P q C C'` for every transfer \(\xi\), where \(q\) is the class map `ξ.transfer.val`. The triple is chosen before \(\xi\) is fixed, so it serves all transfers at once. This proves the first two clauses.

## The global trace

Fix \(\xi\) and a linear parameter \(\psi\), and write \(t = t(\psi)\), \(c = c(\psi)\).

- `HeckePartitionStatement`, applied with common norms, characters and fullness at every level, gives `D.Partition q`. Its `cover` field gives `D.Covers q t c`.
- `HeckeDiscrete.operator_traceClass` turns the counted discrete spectrum into trace class of `D.operator q t c f` for every test \(f\).
- With these two inputs, `HeckeDiscreteStatement` gives a unique linear form \(M\) with `D.IsTrace q t c M`, and shows that `D.IsTrace` and `D.AtLevels` agree. So \(M\) also satisfies `D.AtLevels`. The uniqueness asserted in the target follows because each candidate satisfies `D.IsTrace` in particular.
- For every global part \(a\) in the fibre, `HeckeDiscrete.mult_pos` uses the counted spectrum to give \(0 < m(a)\). The second conjunct of `HeckeMultiplicityStatement` gives trace class of the operator on a single copy for every test, and its third conjunct gives a realization on every symmetric test space.
- The value of \(M\) at \(f\) is the trace of `D.operator q t c f`, by `D.IsTrace`. The second conjunct of `HeckeMultiplicityStatement` writes that trace as the `HasSum` of \(m(a)\) times the single-copy characters.

## One level

Let \(S\supseteq V\) be an admissible level with joint data \(J\) = `D.level S h` at which `H.AtRadius J t (I t)` holds. Since \(t\ge 0\), `B.Stabilizes` gives `ExpandsAt X.V (I t) (R t)`, and `B.Expansions` gives `Expands X.V (I t) (R t) (C t)`. With these, the second conjunct of `HeckeSplitStatement` applies to the ordinary group, to \(D\) (for which `D.level S J.good = J` holds by definition), and to coverage and trace class as above. It gives a unique form \(m\) with `D.IsTrace q t c m` and the comparison `H.Comparison J q t c (C t) (fun f => m (includeLevel f))`. Uniqueness in `HeckeDiscreteStatement` gives \(m = M\), so the comparison holds for \(M\). This proves the comparison clause, and the proof keeps it as the helper `level` for the remaining clauses.

Write \(T\) for the fibre `J.fibre (q ∘ classOf) t c`. By definition `P.form q C ψ` is `X.component q (C t) c`. For a test \(f\) at level \(S\), the comparison gives
\[
  \texttt{X.component q (C t) c}(f) = M(f) + \texttt{H.remainder J T f}.
\]
Subtracting \(M(f)\) (`add_sub_cancel_left`) gives the remainder identity for `P.form q C ψ - M`. For tests \(g\) matching \(f\), the class identity of `B.Specializes` at \(t\) feeds the last field of the comparison, with the system `B` and the class decomposition \(C'_t\). This gives the endoscopic identity: \(M(f)\) plus the remainder equals \(\sum_{e}\iota_e\) times the stable contribution through the composite transfer. By definition the contribution `B.contribution P q C' ψ e` is the component at \(c\) of the class decomposition \(C'_t\) at \(e\), on the stage `B.Y e` and regrouped along \(q\) composed with the class map `(B.M e).T.transfer.val`. This is the summand on the right side of the last field of the comparison.

## Empty proper selections

Assume that `H.AtRadius` holds and the proper selections are empty at every admissible level. To show `P.form q C ψ = M`, it suffices by `LinearMap.ext` to compare the two forms at a global test \(f\). The test space gives \(f\) a Hecke bound. The second conjunct of `HeckeLevelsStatement`, applied to the compatible levels of \(X\) and the initial set \(V\), gives a level \(S\supseteq V\) that contains every test with this bound. So \(f\) is the inclusion of a test \(f_S\) at level \(S\). At \(S\) the helper `level` gives the comparison. Its field for empty proper selections makes the remainder zero, and the component equality then gives `X.component q (C t) c` \((f_S) = M(f_S)\), which is the claim at \(f\).
