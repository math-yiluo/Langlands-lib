# The hyperspecial condition on a twisted space

`Langlands.Stabilization.Conventions.HyperspecialStatement` compares the
hyperspecial condition of Mœglin–Waldspurger I.6.1 with an ordinary pinned
hyperspecial level. It states a sufficient criterion for a twisted level,
the equality of the identity chart with the Library's ordinary space,
the exact reduction of the level requirement at the identity, and the
splitting consequence for a quasi-split group.

## Conventions

Let $F$ be a nonarchimedean local field. Write $E=F^{\rm nr}$ for the
inertia fixed field in the separable closure, and $R$ for its valuation
ring. The test `groupUnramified` in (2) asks for quasi-splitness over $F$
and a split maximal torus over $E$. The character condition (3) and the
numerical hypothesis on p are separate from the geometric test here.

In (4), MW ask for **existence** of a hyperspecial subspace. Use a rational
origin $d$ and write $\delta=\operatorname{ad}_d$ for its algebraic action.
The rational chart $x\mapsto xd$ identifies the space with
`TwistedSpace.ofAut (rationalPoints.mapEquiv δ)`. The right action by $y$
sends $x$ to $x\delta(y)$. Thus $\operatorname{ad}_{xd}$ is
$\operatorname{Int}(x)\circ\delta$. The chart applies to every nonempty
rational twisted space with its choice of origin. An empty rational locus
cannot have a hyperspecial coset.

* A `PinnedLevel` presents the model attached to an $F$-pinning by its
  integral pinning over $R$. Its reductive model $M$ has
  $K=M(\mathfrak o_F)$ and $K^{\rm nr}=M(R)$ in the given generic fibre.
  `GaloisCompatiblePinningData` gives the split pinning over $E$ with
  descended torus, Galois action on the base, vectors and root maps.
  `integralPinning` requires the torus to extend to a closed split torus
  of the model and, for each pinned simple vector $X_\alpha$, requires
  $cX_\alpha\in\operatorname{Lie}(M_R)$ exactly for $c\in R$. This is the
  integral root-line formulation of the pinning, fixing the scales of the
  simple root vectors. The statement works with such presentations. It
  does not prove the Bruhat–Tits construction or classification of models.
* For (a), `TwistedUnit` requires compactness and openness and the equality
  $Kxd=xdK$. This equality expresses normalization and specifies the coset.
  For (b) take $xd=ke$ with $k\in K^{\rm nr}$ and $e$ preserving the
  pinning. Equivalently $t=k^{-1}\in K^{\rm nr}$ makes
  $\operatorname{Int}(t)\circ(\operatorname{Int}(x)\circ\delta)_E$ the
  group map of a pinned automorphism. This is `PinnedLevel.correctable`.
  One can choose $xd$ itself as the origin of the coset, since replacing
  the origin by a left $K$-translate preserves the coset equality.

The conclusion for $\delta=1$ retains exactly `Nonempty (PinnedLevel G)`.
The statement makes no inference from unramifiedness of the group alone
to the existence of a *twisted* hyperspecial coset. MW give the example
of the determinant-$d$ space for $\mathrm{SL}_n$ on the same page.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), I.6.1, printed p. 156 (PDF p. 184), (1)–(4),
especially (a), (b) and the remark after (4).
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
