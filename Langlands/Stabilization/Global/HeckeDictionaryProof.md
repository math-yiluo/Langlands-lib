# The ordinary character dictionary on a projected test: proof

`Langlands.Stabilization.Global.heckeDictionary` proves
[`HeckeDictionaryStatement`](HeckeDictionary.md), the comparison of the
component invariant trace at a fixed radius with the adelic traces over
the shell of that radius, and its sum over the radii, in the untwisted case
of Arthur, *The Endoscopic Classification of Representations*, §3.2
(compare Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.5.1–3).

Fix a presentation `C : HeckeComponent Y X`, an adelic spectrum
`S : AdelicSpectrum D K ram I` with norms `N`, coefficients `a : I → ℂ`,
a Hecke test `f : X.D.space` and an adelic test `φ : D.Test`. Write
$g_i = a_i\,\operatorname{tr}\pi_i(\varphi)$ for
`a i * (S.rep i).character φ`, and $s_t\subseteq I$ for the set of indices
with `N.imaginarySize (S.infinitesimal i) = t`.

## One radius

Let `d : C.Dictionary S N a t f φ`.

1. **The component expansion.** The third clause of
   `HeckeComponentStatement` at the radius $t$ is
   `C.OnComponent t f`. Applied to the lift $h$ = `d.lift`, with its
   central projection `d.project` and estimates `d.estimated`, its second
   part is
   $$\sum_{\pi\in\texttt{C.part.support }t}
   a_{\mathrm{disc}}(\pi)\,\operatorname{tr}\pi(h)=\texttt{C.invariant t f},$$
   where $a_{\mathrm{disc}}(\pi)\operatorname{tr}\pi(h)$ is
   `C.part.data.aDisc π.val * π.val.character C.part.dg h.val`.
2. **Transport to the adelic spectrum.** By `d.weight` and `d.character`,
   the summand at $\pi$ equals $g_{\iota(\pi)}$, where $\iota$ is the
   injection `d.index`. By `d.size`, $\iota(\pi)\in s_t$, so the summand is
   also the value at $\iota(\pi)$ of the indicator $\mathbf 1_{s_t}g$.
   Hence $(\mathbf 1_{s_t}g)\circ\iota$ has sum `C.invariant t f`.
3. **Extension by zero.** If $i$ is not in the range of $\iota$, then
   $\mathbf 1_{s_t}g$ vanishes at $i$: either $i\notin s_t$, or
   $i\in s_t$ and `d.outside` gives $a_i=0$ or
   $\operatorname{tr}\pi_i(\varphi)=0$. `Function.Injective.hasSum_iff`
   therefore gives that $\mathbf 1_{s_t}g$, as a family on all of $I$, has
   sum `C.invariant t f`.
4. **Regrouping by infinitesimal character.** `HasSum.tsum_fiberwise`
   along `S.infinitesimal`, valid in the complete Hausdorff group
   $\mathbb C$, gives that the fibre sums
   $\nu\mapsto\sum_{i:\ \texttt{S.infinitesimal }i=\nu}(\mathbf 1_{s_t}g)_i$
   over all infinitesimal characters $\nu$ have sum `C.invariant t f`. If
   $\nu$ is not of imaginary size $t$, every index of its fibre lies outside
   $s_t$ and the fibre sum is $0$; `Function.Injective.hasSum_iff` for the
   inclusion `Subtype.val` of `Shell N t` restricts the sum to the shell.
5. **The fibre sums are the traces.** For $\nu$ in the shell, `tsum_subtype`
   writes the fibre sum as the sum over $I$ of the indicator of the fibre
   applied to $\mathbf 1_{s_t}g$. On the fibre, $i\in s_t$ since $\nu$ has
   size $t$, and `S.infinitesimalPart a ν` is $a$; off the fibre both
   sides are $0$. So the summands agree termwise with those of
   `S.traceAt a ν φ`, which is
   $\sum_i(\texttt{S.infinitesimalPart a ν})_i\operatorname{tr}\pi_i(\varphi)$.

This is the first conclusion, `HasSum (fun ν : Shell N t => S.traceAt a ν.val φ) (C.invariant t f)`.
The equality `C.invariant t f = piece S N a t φ` follows by uniqueness of
sums (`HasSum.tsum_eq`), since `piece S N a t φ` is by definition the sum
$\sum'_{\nu\in\texttt{Shell N t}}$ `S.traceAt a ν φ`.

## All radii

Assume `S.IsSemiFinite N a` and a dictionary at every $t\ge 0$.
`HeckeRegroupStatement`, applied to the unit sum and level sum statements,
to `S`, `N`, `a`, semi-finiteness and the test $\varphi$, gives in its
second clause that $t\mapsto$ `piece S N a t φ` over $t\ge 0$ has sum
`S.trace a φ`. At each $t\ge 0$ the equality of the previous section, for a
dictionary chosen from the hypothesis, replaces `piece S N a t φ` by
`C.invariant t f`.

## Inputs used

Of the dictionary, the proof uses `lift`, `project`, `estimated`, `index`,
`size`, `weight`, `character` and `outside`; the fields `theta`, `omega`
and `compact` are not needed for this regrouping. Of the assumed
statements, `HeckeComponentStatement` is used through `OnComponent`, and
`HeckeRegroupStatement` through its radius decomposition of the trace;
`AdelicUnitSumStatement` and `AdelicLevelSumStatement` are used only as
the hypotheses of `HeckeRegroupStatement`.

## Declarations

Public: `Langlands.Stabilization.Global.heckeDictionary`.

## Dependencies

- `Langlands.Stabilization.Global.HeckeDictionary` (the statement), which
  imports `Langlands.Stabilization.Global.HeckeComponent`
  (`HeckeComponent.OnComponent`, `HeckeComponentStatement`) and
  `Langlands.Stabilization.Global.HeckeRegroup` (`HeckeRegroup.Shell`,
  `HeckeRegroup.piece`, `HeckeRegroupStatement`), and through it
  `Langlands.Stabilization.Spectral.AdelicSemiFinite`
  (`AdelicSpectrum.traceAt`, `AdelicSpectrum.infinitesimalPart`,
  `AdelicSpectrum.trace`).
- Mathlib: `Function.Injective.hasSum_iff`, `HasSum.tsum_fiberwise`,
  `tsum_subtype`, `HasSum.tsum_eq`.
