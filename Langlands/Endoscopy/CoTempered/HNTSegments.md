# Segment combinatorics of highly non-tempered summands

`Langlands.Endoscopy.CoTempered.HNTSegments` defines the multisegments that
enter the definition of highly non-tempered summands in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504v3, §6.4, Definition 6.4.1,
p. 109), and proves their elementary properties. Everything here is
combinatorics of segments; no representation is involved. All declarations
are in the namespace `Langlands.Endoscopy.CoTempered.HighlyNonTempered`.

## Setting in the source

Let $E$ be a $p$-adic field, $\rho = \rho_{\rm GL}$ an irreducible unitary
supercuspidal representation of $\mathrm{GL}_d(E)$, and $a = 2\alpha+1$,
$b = 2\beta+1$ positive integers. In the source the $A$-parameter
$\rho\boxtimes S_a\boxtimes S_b$ of $\mathrm{GL}_{abd}(E)$ has the
representation $\pi_{\rm GL}$, the Langlands quotient of the standard module
$$
I(m_{\rm GL}) = \Delta([-\alpha,\alpha]_\rho)|\cdot|^{\beta}\times
\Delta([-\alpha,\alpha]_\rho)|\cdot|^{\beta-1}\times\cdots\times
\Delta([-\alpha,\alpha]_\rho)|\cdot|^{-\beta}.
$$
For $x\le y$ with $y-x\in\mathbb Z$ the segment $[x,y]_\rho$ is
$\{\rho|\cdot|^x,\rho|\cdot|^{x+1},\dots,\rho|\cdot|^y\}$.

Definition 6.4.1 fixes $\kappa\in\{1,\tfrac12\}$ with $\beta-\kappa\in\mathbb Z$
and, for the multisegment $m_0$ of the standard module $I(m_0)\rtimes\tau_0$ of
$\pi_0$, the multisegment
$$
m = m_0 + 2[-\alpha+\beta,\alpha+\beta]_\rho + 2[-\alpha+\beta-1,\alpha+\beta-1]_\rho
+ \dots + 2[-\alpha+\kappa,\alpha+\kappa]_\rho .
$$

## Library conventions

A `Segment` of the Library is Zelevinsky's $[\sigma,\nu^{\ell-1}\sigma]$,
recorded by its beginning $\sigma$ (a `CuspidalDatum`) and its length
$\ell\ge 1$; `CuspidalDatum.twist s` is $\sigma\mapsto\nu^s\sigma$ with
$\nu=|\det|$. A `Multisegment` is a `Multiset` of segments. Thus $[x,y]_\rho$
is the segment with beginning `ρ.twist x` and length $y-x+1$. The unitarity
of `ρ` plays no role in the combinatorics and is not assumed here.

## Definitions

- `halfSpan a` is $\alpha=(a-1)/2$ for `a : ℕ+`; `halfSpan b` is $\beta$.
- `kappa b` is $\tfrac12$ for even $b$ and $1$ for odd $b$.
- `centeredSegment ρ a c` is $[c-\alpha,c+\alpha]_\rho$, the segment of length
  $a$ with beginning `ρ.twist (c - halfSpan a)`. Its special representation is
  $\Delta([-\alpha,\alpha]_\rho)|\cdot|^c$; $c$ is its centre.
- `glMultisegment ρ a b` is $m_{\rm GL}$: the image of $j\mapsto$
  `centeredSegment ρ a (β - j)` on $j\in\{0,\dots,b-1\}$, centres
  $\beta,\beta-1,\dots,-\beta$.
- `upperHalf ρ a b` is the image of the same map on $j<\lfloor b/2\rfloor$:
  centres $\beta,\beta-1,\dots,\kappa$ (see `kappa_le_halfSpan_sub_iff`).
- `lowerHalf ρ a b` is the image of $j\mapsto$ `centeredSegment ρ a (-(β - j))`
  on $j<\lfloor b/2\rfloor$: centres $-\beta,\dots,-\kappa$.
- `multisegment ρ a b m₀` is $m = m_0 + 2\cdot$`upperHalf ρ a b`, the
  multisegment of Definition 6.4.1.

## Results

On $\kappa$:

- `kappa_of_even`, `kappa_of_odd`, `kappa_eq_one_or_eq_half`, `kappa_pos`.
- `halfSpan_sub_kappa`: $\beta-\kappa=\lfloor b/2\rfloor-1$.
- `exists_int_halfSpan_sub_kappa`: $\beta-\kappa\in\mathbb Z$.
- `eq_kappa_of_sub_int`: an $x\in\{1,\tfrac12\}$ with $\beta-x\in\mathbb Z$ equals
  $\kappa$. Together with the previous item this says that `kappa` is the
  number $\kappa$ of Definition 6.4.1.
- `kappa_le_halfSpan_sub_iff`: for $j\in\mathbb N$, $\kappa\le\beta-j$ iff
  $j<\lfloor b/2\rfloor$.

On centred segments:

- `centeredSegment_length`, `centeredSegment_rank`, `centeredSegment_degree`
  (degree $a\cdot\operatorname{rank}\rho$), `centeredSegment_base`.
- `centeredSegment_last`: the end of $[c-\alpha,c+\alpha]_\rho$ is
  $\rho|\cdot|^{c+\alpha}$.
- `twist_centeredSegment`: $\nu^s[c-\alpha,c+\alpha]_\rho=[s+c-\alpha,s+c+\alpha]_\rho$.
- `centeredSegment_midpoint`: twisting the beginning by $(\ell-1)/2$, $\ell$ the
  length, gives $\rho|\cdot|^c$. This is the midpoint normalization used by
  `Classification.SquareIntegrableSegmentParameter`, where a square-integrable
  segment head has a unitary supercuspidal representative of its
  midpoint-twisted beginning.

On the multisegments:

- `mem_upperHalf_iff`: the segments of `upperHalf ρ a b` are exactly the
  `centeredSegment ρ a c` with $\kappa\le c\le\beta$ and $\beta-c\in\mathbb Z$,
  that is, the segments $[-\alpha+\beta,\alpha+\beta]_\rho,\dots,
  [-\alpha+\kappa,\alpha+\kappa]_\rho$ of Definition 6.4.1.
- `upperHalf_centre_pos`: each of them has a centre $c>0$ (indeed $c\ge\kappa$).
- `multisegment_def`: $m = m_0 + $ `upperHalf` $+$ `upperHalf`.
- `card_glMultisegment` ($b$), `card_upperHalf`, `card_lowerHalf`
  ($\lfloor b/2\rfloor$), `upperHalf_le_glMultisegment`.
- `degree_glMultisegment`: $\deg m_{\rm GL} = b\cdot a\cdot\operatorname{rank}\rho$,
  the size $abd$ of $\mathrm{GL}_{abd}(E)$; `degree_upperHalf`,
  `degree_lowerHalf`: $\lfloor b/2\rfloor\cdot a\cdot\operatorname{rank}\rho$;
  `degree_add`: degree is additive; `degree_multisegment`:
  $\deg m = \deg m_0 + 2\lfloor b/2\rfloor\cdot a\cdot\operatorname{rank}\rho$.
- `glMultisegment_eq`: $m_{\rm GL}$ = `upperHalf` $+$ `lowerHalf` $+$
  ($0$ if $b$ is even, $\{[-\alpha,\alpha]_\rho\}$ if $b$ is odd). So the
  segments added twice to $m_0$ are the segments of $m_{\rm GL}$ with positive
  centre, and for odd $b$ the remaining segment of centre $0$ is
  $[-\alpha,\alpha]_\rho$, the one in $\tau\hookrightarrow
  \Delta([-\alpha,\alpha]_\rho)\rtimes\tau_0$ in the case $\kappa=1$ of
  Definition 6.4.1.

## Proofs

The statements on $\kappa$ split on the parity of $b$ (`Nat.even_or_odd'`)
and compute in $\mathbb R$; uniqueness of $\kappa$ reduces to $2k=\pm1$ having
no integer solution. `mem_upperHalf_iff` takes $j=\beta-c$ and uses
`kappa_le_halfSpan_sub_iff`. The degree statements unfold
`Multisegment.degree` as the sum of the segment degrees. For
`glMultisegment_eq` both sides are written as sums of singletons over
`Finset.range`; the range $\{0,\dots,b-1\}$ is split at $\lfloor b/2\rfloor$
(`Finset.sum_range_add`, and `Finset.sum_range_succ'` for the centre-$0$ term
when $b$ is odd), and the part of the indices beyond the centre is reversed
with `Finset.sum_range_reflect`, matching $\beta-(b-1-j)=-(\beta-j)$ with
`lowerHalf`.
