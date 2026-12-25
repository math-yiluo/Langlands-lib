# Proof of the radius decomposition of a semi-finite adelic trace

`heckeRegroup` proves [HeckeRegroupStatement](HeckeRegroup.md). The statement relates the trace of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.3 (iii)–(v), summed over infinitesimal characters, to the grouping by the size of the imaginary part in Arthur, *The endoscopic classification of representations*, §3.2, (3.2.3). The implemented proof is a formal deduction from the two hypotheses of the statement, `AdelicUnitSumStatement` and `AdelicLevelSumStatement`, and from the definitions of `AdelicSpectralNorms`, `AdelicSpectrum.traceAt`, `AdelicSpectrum.trace` and `HeckeRegroup.piece`. It does not follow a printed argument.

Fix a semi-finite family $a$ on the spectrum $S$, spectral norms $N$ and a test $f$.

## Nonnegativity of the imaginary sizes

The field `N.spec` gives a split Cartan subalgebra $H$, a basis $(b_i)$ of $H$ and a real linear automorphism $T$ of $\mathbb R^n$. For every infinitesimal character $\nu$ it gives a Harish-Chandra parameter $\Lambda$ of $\nu$, and for every such $\Lambda$ it gives, with $u_i=\operatorname{Im}\Lambda(b_i)$,
$$N_{\rm im}(\nu)=\sqrt{\textstyle\sum_i (Tu)_i^2}$$
(`parameterSize`). A square root is nonnegative (`Real.sqrt_nonneg`), so $N_{\rm im}(\nu)\ge 0$. Only the existence of one parameter for each $\nu$ is needed.

## Absolute summability in the infinitesimal character

Let $d$ be any semi-finite family on $S$; the proof applies this step to $a$ and, for subtraction, to a second family $b$. The first conjunct of `AdelicUnitSumStatement` holds eventually along `atTop` on finite sets of finite places. Since this filter is not trivial, it gives a set $V\supseteq$ `ram` with `IsUnitOff K.L V f.val`. At this $V$ the statement gives:

- for every $\nu$, the terms `S.trace (S.part d V ν c) f` over the outside characters $c$ at $V$ have sum `S.traceAt d ν f`;
- the norms of the inner sums $\sum_c$ `S.trace (S.part d V ν c) f` are summable over $\nu$.

By the first item each inner sum equals `S.traceAt d ν f` (`HasSum.tsum_eq`). The second item then says that $\nu\mapsto$ `‖S.traceAt d ν f‖` is summable. The proof also keeps the first item at every admissible $V'$, which is the same statement applied at $V'$. Of `AdelicUnitSumStatement`, the conjunct on unramified constituents, the finiteness of the support in $c$ and the summation identity for `S.trace` are not used. The `absolute` field of `IsSemiFinite` is not used either.

On a shell `Shell N t`, the subtype of characters with $N_{\rm im}(\nu)=t$, the norms remain summable (`Summable.subtype`). This is the absolute convergence asserted for each $t$.

## The sum over nonnegative radii

Since ℂ is complete and the norms are summable, the traces $\nu\mapsto$ `S.traceAt a ν f` are summable (`Summable.of_norm`). They have sum their `tsum`, which is `S.trace a f` by definition. Let $r$ be the radius map from infinitesimal characters to the subtype $\{t\in\mathbb R: t\ge 0\}$ that sends $\nu$ to $N_{\rm im}(\nu)$, which lies in the subtype by the nonnegativity above. `HasSum.tsum_fiberwise` along $r$ shows that the sums over the fibres $r^{-1}\{t\}$ have sum `S.trace a f`.

For each $t\ge0$, the fibre $r^{-1}\{t\}$ and `Shell N t` are subtypes cut out by equivalent conditions: $r(\nu)=t$ holds if and only if $N_{\rm im}(\nu)=t$, by `Subtype.ext`. The equivalence `Equiv.subtypeEquivRight` does not change the underlying character. By `Equiv.tsum_eq` the fibre sum is `piece S N a t f`. This gives the asserted `HasSum` over $\{t : t\ge0\}$.

## The inner sums on a shell

Let $V\supseteq$ `ram` with `IsUnitOff K.L V f.val`. The first item of the previous section at $V$ gives the asserted `HasSum` for every $\nu$ in the shell. Rewriting each inner sum as `S.traceAt a ν f`, the remaining claim is that the traces on `Shell N t` have sum `piece S N a t f`. This holds because they are summable on the shell and `piece S N a t f` is their `tsum` by definition.

## Subtraction of semi-finite families

Let $b$ be a second semi-finite family. Apply `AdelicLevelSumStatement` with the index type `Bool`, the families $a$ at `true` and $b$ at `false`, and the weights $1$ and $-1$. The extra ramification is $r_j=\varnothing$ and the index sets are $E(V)$ = `Finset.univ`. Its hypotheses hold as follows.

- Each family is semi-finite on `S.atRam ∅`. The fields of `IsSemiFinite` for `S.atRam ∅` are those for $S$, except that `finite_labels` and `finite_at_label` range over $V\supseteq$ `ram ∪ ∅`, which is `ram` by `Finset.union_empty`.
- The condition $j\in E(V)\iff r_j\subseteq V$ holds because both sides are always true. The ramification hypothesis, which asks for $r_j\subseteq V$, holds because $r_j=\varnothing$.
- For the common archimedean bound, given test types $T$ take the maximum of the two bounds in the `real_bound` fields of $a$ and $b$.

The weighted family $\sum_j z_j a_j$ (`weightedFamily`) is $1\cdot a+(-1)\cdot b=a-b$, by `tsum_fintype` and the sum over `Bool`. Choose an admissible $V$ as above. The trace identity of `AdelicLevelSumStatement` at $V$ and $f$ gives
$$\texttt{S.traceAt}\,(a-b)\,\nu\,f=\texttt{S.traceAt}\,a\,\nu\,f-\texttt{S.traceAt}\,b\,\nu\,f$$
for every $\nu$. Both families have summable traces on `Shell N t`, by the previous sections applied to $a$ and to $b$. So `Summable.tsum_sub` gives `piece S N (a - b) t f = piece S N a t f - piece S N b t f`.
