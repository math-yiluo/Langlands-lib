# Compact support of the stable compact weighted integrals (MW VIII.2.5)

Module `Langlands.Stabilization.Local.StableSupport` states that the compactness
property of the compact weighted orbital integrals passes to their stable variant.
It contains one statement, `StableSystem.StableSupportStatement`, and does not prove it.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
chapter VIII, §2.5, printed pp. 960–961 (source
`moeglin-waldspurger-2016-twisted-stabilization-2`). There $(G,\tilde G,\mathbf a)$ is
quasi-split and of inner type, $\tilde M$ is a Levi space of $\tilde G$, and for a
stable geometric distribution
$\boldsymbol\delta\in D^{st}_{g\acute eom}(\tilde M(F))\otimes\mathrm{Mes}(M(F))^*$
the stable compact weighted integral is defined by "the usual formula"

$$
{}^cS^{\tilde G}_{\tilde M}(\boldsymbol\delta,f)={}^cI^{\tilde G}_{\tilde M}(\boldsymbol\delta,f)
-\sum_{s\in Z(\hat M)^{\Gamma_F}/Z(\hat G)^{\Gamma_F},\ s\neq1}
i_{\tilde M}(\tilde G,\tilde G'(s))\,{}^cS^{G'(s)}_{M}(\boldsymbol\delta,f^{G'(s)}),
$$

with ${}^cI^{\tilde G}_{\tilde M}$ the compact variant of the weighted orbital integrals
of VIII.1.9. The source then remarks: "Par récurrence, on voit que notre distribution
vérifie la propriété de compacité 1.9(2)." That property reads: for every $f$ there is a
compact $\Omega\subset\tilde M(F)$ such that
${}^cS^{\tilde G}_{\tilde M}(\boldsymbol\delta,f)=0$ whenever the support of
$\boldsymbol\delta$ does not meet $\Omega^M=\{m^{-1}\gamma m:m\in M(F),\gamma\in\Omega\}$.
This module states that remark. (The stability of
$f\mapsto{}^cS^{\tilde G}_{\tilde M}(\boldsymbol\delta,f)$, the proposition of VIII.2.5,
proved in VIII.4.2, is a different assertion and is not stated here.)

## Lean formulation

The recursion is the one of `Langlands.Stabilization.Local.StableTheta`. A
`StableSystem A B W` has one node `G : ι` for each ambient space met in the recursion
(the space $\tilde G$ and the endoscopic groups $G'(s)$ below it, the bottom Levi
$\tilde M$ fixed); `(A G).Q` are the ordinary orbital classes and `(B G).Q` the stable
ones, with the projection `proj G`. For a node `G`, `Proper G` indexes the parameters
$s\neq1$, `child G s` is the node of $G'(s)$, `coeff G s` is the coefficient
$i_{\tilde M}(\tilde G,\tilde G'(s))$, `transfer G s` is the transfer $f\mapsto f^{G'(s)}$
to stable classes of $G'(s)$, and `lift` chooses lifts of stable classes to ordinary
ones. For a row `cI` (one linear form on `(A G).Q` per node),
`S.stableIntegral cI = S.subtract cI` is the recursive subtraction
`cI G − ∑ s, coeff G s • (subtract at child G s) ∘ lift ∘ transfer G s`, and
`S.stable cI G = (S.subtract cI G) ∘ lift G` is its value on stable classes.

Compact support is `Langlands.Stabilization.Local.SupportedOnCompact` of the module
`CompactWeighted`: for a group `M` acting on a topological space `X`, distributions
indexed by `Γ` with supports `supp γ ⊆ X`, a family `F : Γ → E → ℂ` is compactly
supported when for every input `e` there is a compact `Ω ⊆ X` with `F γ e = 0` for every
`γ` whose support is disjoint from `saturation M Ω`. The same `M`, `X`, `supp` serve all
nodes: the distribution $\boldsymbol\delta$ lives on the bottom Levi $\tilde M$ in every
term of the recursion.

`StableSupportStatement`: let `S : StableSystem A B W`, `M` act on `X`,
`supp : Γ → Set X` and `cI : Γ → Row A ℂ`. If for every node `G` the family
`γ ↦ cI γ G` on `(A G).Q` is `SupportedOnCompact M supp`, then for every node `G`

1. the family `γ ↦ S.stableIntegral (cI γ) G` on `(A G).Q` is
   `SupportedOnCompact M supp`, and
2. the family `γ ↦ S.stable (cI γ) G` on `(B G).Q` is `SupportedOnCompact M supp`.

The hypothesis is the conclusion of `CompactSystem.SupportStatement` (VIII.1.9(2)) at
each node. Part 1 is the property for the distribution
$f\mapsto{}^cS^{\tilde G}_{\tilde M}(\boldsymbol\delta,f)$ on $I(\tilde G(F))$ as it is
used in VIII.4.2; part 2 is the same property on stable classes, where the lower terms
are evaluated through the chosen lifts. Neither part assumes that the subtraction
descends to stable classes.

## Expected proof

Strong induction on `S.dim G`, which drops along `child`. Unfold `subtract` once
(`WellFounded.fix_eq`). For an ordinary class `x`, take the compact set given by the
hypothesis for `cI γ G x` and, for each of the finitely many `s : Proper G`, the compact
set given by induction for the input `lift (transfer G s x)` at `child G s`; their union
`Ω` is compact, and since `saturation M` is monotone, every term vanishes when the support
of `γ` misses `saturation M Ω`. Part 2 follows from part 1 applied to `lift G y`.
