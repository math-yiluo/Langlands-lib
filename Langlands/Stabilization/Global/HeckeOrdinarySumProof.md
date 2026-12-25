# Stable subtraction in the ordinary specialization: proof

`Langlands.Stabilization.Global.heckeOrdinarySum` proves
[`HeckeOrdinarySumStatement`](HeckeOrdinarySum.md). This is the comparison of
the ordinary residual at each nonnegative radius with the piece of the stable
coefficients, and of its sum over the radii with `stableDiscrete`. In the
untwisted quasisplit case it compares Arthur, *The endoscopic classification
of representations*, §3.2, pp. 134–135, with Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.8,
pp. 1216–1217.

Fix the laws `L : HeckeRegroup.Laws`, the component statement, the proper
subtraction statement `HeckeProperStatement`, the dictionary statement
`HeckeDictionaryStatement`, and a diagram `D : HeckeDiagram A` with
`D.Inputs`. For a comparison `P : HeckeDiagram.OrdinaryStep D i`, write $S$
for `P.spectrum`, $N$ for `P.norms`, $d$ for `P.d`, $B$ for `P.B`,
$\varphi$ for `P.φ`, $f$ for `includeLevel P.f`, and
$b$ = `P.B.stableCoefficients P.stability P.d` for the stable coefficients.
For coefficients $a$, $\operatorname{piece}_t(a)$ denotes
`piece S N a t φ`, the sum of `S.traceAt a ν φ` over the shell of radius
$t$.

## The stable coefficients

The last clause of `AdelicDiscreteDecompositionStatement` (the field
`L.decompose`) applies to $B$ with `P.inputs` and the stability datum
`P.stability`. The other inputs are $d$ with its semi-finiteness `P.finite`,
the distribution `S.trace d`, which is the trace of $d$ by `rfl`, and the
exhaustion `P.proper` of the proper family. It gives two facts:

- $b$ is semi-finite for $N$;
- `S.trace b = B.stableDiscrete P.stability (S.trace d)`.

## The first assertion: induction on `Aligned`

The first assertion is proved by induction on `HeckeDiagram.Aligned`. Its
only constructor `step` takes a comparison `P` at the index $i$, with the
test `includeLevel P.f` and the evaluation `P.evaluation`. For every active
source `j : P.B.E P.V`, its hypothesis gives the class
`c = (P.classes j).val` and an aligned datum at `A.next i c` with the
ordinary test `P.h c` and the evaluation `sourceTest P.B j (P.g j)`. The
induction hypothesis then gives, for every $t\ge 0$,
$$
\texttt{D.residual (A.next i c) t (P.h c)}
 = \texttt{value P.B j t (P.g j)},
$$
since `(sourceTest P.B j g).atSize t` and `value P.B j t g` both unfold to
the piece of the stable coefficients of the source `P.B.source j` on $g$.
The proof of the step uses only this half of the induction hypothesis.

### One radius

Fix $t\ge 0$.

1. **Dictionary.** `P.dictionary t` gives a dictionary
   `(D.C i).Dictionary S N d t f φ`. The first clause of
   `HeckeDictionaryStatement`, applied with the component statement and
   `L.regroup`, `L.unit`, `L.finite`, identifies the invariant trace:
   `(D.C i).invariant t f = piece_t(d)`.
2. **Spectral subtraction.** The last clause of `HeckeSizeStatement` (the
   field `L.size`) is applied to $B$ with `P.inputs`, `P.sizes`, the places
   `P.V ⊇ P.ram`, the unit test `P.unit`, the matching tests `P.g` with
   `P.matching`, and the semi-finite coefficients $d$. It gives
   $$\operatorname{piece}_t(b)=\operatorname{piece}_t(d)
   -\texttt{endoscopic P.B P.V t P.g},$$
   where `endoscopic P.B P.V t P.g` is
   $\sum_{j\in B.E(V)} B.\mathrm{weight}(j)\cdot\texttt{value P.B j t (P.g j)}$.
3. **Proper subtraction.** `HeckeProperStatement` gives
   `D.ProperAt i t`. Its field `subtract`, at the level `P.W ⊇ (D.X i).V`
   with the ordinary matching `P.ordinaryMatch`, gives
   $$\texttt{(D.C i).invariant t f}-\texttt{D.residual i t f}
   =\sum_{c\in\texttt{D.active i P.W}}\iota(c)\cdot
   \texttt{D.residual (A.next i c) t (P.h c)},$$
   with $\iota$ = `(D.proper i).iota`.
4. **Reindexing.** Both finite sums are written over the subtypes with
   `Finset.sum_coe_sort` and compared along the bijection
   `P.classes : P.B.E P.V ≃ D.active i P.W` with `Fintype.sum_equiv`. Term
   by term, `P.weight j` turns $B.\mathrm{weight}(j)$ into
   $\iota(c)$, and the induction hypothesis turns the value of the source
   into the residual at `A.next i c`. Hence `endoscopic P.B P.V t P.g`
   equals the right side of step 3.
5. **Conclusion.** Combining steps 1–4,
   $$\texttt{D.residual i t f}
   =\texttt{(D.C i).invariant t f}-\texttt{endoscopic P.B P.V t P.g}
   =\operatorname{piece}_t(d)-\texttt{endoscopic P.B P.V t P.g}
   =\operatorname{piece}_t(b),$$
   and $\operatorname{piece}_t(b)$ is `P.evaluation.atSize t` by
   definition. The last rearrangement is `ring`.

### The sum over radii

Since $b$ is semi-finite, the second clause of `HeckeRegroupStatement` (the
field `L.regroup`, with `L.unit` and `L.finite`) gives
$$\sum_{t\ge 0}\operatorname{piece}_t(b)=\texttt{S.trace b φ}$$
as a `HasSum` over `{t : ℝ // 0 ≤ t}`. By the identity at each radius the
summands are the residuals `D.residual i t f`. The value `S.trace b φ` is
`P.evaluation.total` by definition.

## The second assertion

Let `P` be a comparison whose evaluation is aligned. Evaluating the trace
identity of the stable coefficients at $\varphi$ gives
`P.evaluation.total = P.stable`, because both sides unfold to
`S.trace b φ` and `B.stableDiscrete P.stability (S.trace d) φ`. The first
assertion, applied to the aligned datum, gives the sum of the residuals
over the nonnegative radii with value `P.evaluation.total`. Rewriting with
this equality gives the value `P.stable`.

The second clause of `HeckeDictionaryStatement` is not used, and neither is
the sum over radii in the induction hypothesis.
