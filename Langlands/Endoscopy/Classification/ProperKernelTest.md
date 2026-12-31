# Detecting descent with one trace sum

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3, §1.10, pp. 29–31) define the normalizer, its component map and the distribution of normalized self-intertwining operators. The following test for descent is a consequence of the [action laws](KernelDescent.md), [finite kernel relations](ProperKernelRelations.md) and [involution trace calculation](ProperInvolutionTrace.md) in the local packet model.

Let $p$ be a Levi presentation with $t$ added general linear blocks. For $h$ in the kernel of the component map, take the chosen word $z_h$ representing $h$. Write $T_h$ for its [word distribution](WordDistribution.md). The distribution `kernelDefect` is

$$
  \Delta_p=\sum_{h\in p.\mathrm{kernelChecks}}(T_1-T_h).
$$

There are at most $t$ differences. Under `ActionLaws` the unit, translate, extension and residual sign laws already hold. `Descent` adds triviality of the paired action on the component kernel. Then `descent_at_depth` gives, inside any prescribed open subgroup $U$, a compact open subgroup $V$ such that for every compact open $L\le V$,

$$
  \Delta_p(\mathbf 1_L/\operatorname{vol}(L))=0
  \quad\Longleftrightarrow\quad \mathrm{Descent}(p).
$$

The level may depend on the operators. Equivalently one can require vanishing on every such indicator inside $U$ (`descent_iff_indicators`), or vanishing of the entire distribution (`descent_iff_defect`).

For the proof, descent makes each difference zero by constancy of the paired operators on component fibres. Conversely `trace_word` expresses each value as the sum of twisted traces over residual packet occurrences times the inverse component index. Cancel this common nonzero scalar. On normalized indicators each difference in the resulting sum counts twice the dimension of a negative eigenspace on fixed vectors, summed over occurrences. By compact detection, sufficiently small levels detect any failure of a tested involution to act trivially. Thus every tested action fixes every vector. Each residual support class has an occurrence, so the finite kernel criterion applies to the paired representation on each class. This proves the missing kernel law and completes descent.
