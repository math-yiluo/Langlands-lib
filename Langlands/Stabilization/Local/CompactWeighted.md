# The compact variant of weighted orbital integrals

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.9 "Une variante des intégrales orbitales pondérées ω-équivariantes",
printed pp. 954–955 (source `moeglin-waldspurger-2016-twisted-stabilization-2`).
The module states assertions (2) and (3) there for the distribution
${}^cI^{\tilde G}_{\tilde M}(\boldsymbol\gamma,f)$ defined by (1). It works in the
linear algebra framework of `Langlands.Stabilization.Local.CompactTheta`
(`CompactSystem`, `CompactSystem.Row`, `CompactSystem.Recursion`), so the
weighted orbital integrals, the compact maps and the invariant distributions
enter as data, and the identities between them that the source uses enter as
hypotheses. The module does not prove the statements.

## The source

Fix a twisted Levi space $\tilde M$, a special compact subgroup $K$ in good
position, and $\boldsymbol\gamma\in D_{g\acute eom}(\tilde M(F),\omega)\otimes
\mathrm{Mes}(M(F))^*$. The weighted orbital integral
$f\mapsto J^{\tilde G}_{\tilde M}(\boldsymbol\gamma,f)$ is defined in vol. 1,
II.1.5, printed pp. 194–196 (source `moeglin-waldspurger-2016-twisted-stabilization-1`).
VIII.1.9 defines, by induction on $\tilde G$,

$$
(1)\qquad {}^cI^{\tilde G}_{\tilde M}(\boldsymbol\gamma,f)
 =J^{\tilde G}_{\tilde M}(\boldsymbol\gamma,f)
 -\sum_{\tilde L\in\mathcal L(\tilde M),\ \tilde L\neq\tilde G}
 {}^cI^{\tilde L}_{\tilde M}(\boldsymbol\gamma,{}^c\phi^{\tilde G}_{\tilde L}(f)),
$$

with ${}^c\phi^{\tilde G}_{\tilde L}$ the compact map of VIII.1.3. The source
remarks that ${}^cI$ is ω-equivariant, i.e. descends to
$I(\tilde G(F),\omega)\otimes\mathrm{Mes}(G(F))$, and then proves:

* (2) for every $f\in I(\tilde G(F),\omega)\otimes\mathrm{Mes}(G(F))$ there is a
  compact $\Omega\subset\tilde M(F)$ such that
  ${}^cI^{\tilde G}_{\tilde M}(\boldsymbol\gamma,f)=0$ whenever the support of
  $\boldsymbol\gamma$ does not meet
  $\Omega^M=\{m^{-1}\gamma m: m\in M(F),\ \gamma\in\Omega\}$;
* (3) ${}^cI^{\tilde G}_{\tilde M}(\boldsymbol\gamma,f)=\sum_{\tilde L\in\mathcal L(\tilde M)}
  I^{\tilde L}_{\tilde M}(\boldsymbol\gamma,{}^c\theta^{\tilde G}_{\tilde L}(f))$.

The proof of (2) uses (1) to reduce, by induction, to the same property of
$J^{\tilde G}_{\tilde M}(\boldsymbol\gamma,f)$: if $\Omega'$ is the support of a
lift of $f$, there is a compact $\Omega$ with $\Omega^M=(\Omega')^G\cap\tilde M(F)$,
and $J^{\tilde G}_{\tilde M}(\boldsymbol\gamma,f)=0$ when the support of
$\boldsymbol\gamma$ misses $\Omega^M$. The proof of (3) applies (3) inductively to
the terms of (1), exchanges the two sums over $\tilde L_2\subset\tilde L_1$, uses
the definition VIII.1.5(1) of ${}^c\theta^{\tilde G}_{\tilde L_2}$, and concludes
with the definition of $I^{\tilde G}_{\tilde M}(\boldsymbol\gamma,\cdot)$ in
vol. 1, II.1.6, printed p. 197: $I^{\tilde G}_{\tilde M}(\boldsymbol\gamma,f)=
J^{\tilde G}_{\tilde M}(\boldsymbol\gamma,f)-\sum_{\tilde L\neq\tilde G}
I^{\tilde L}_{\tilde M}(\boldsymbol\gamma,\phi_{\tilde L}(f))$, with Arthur's map
$\phi_{\tilde L}=\phi^{\tilde G}_{\tilde L}:C^\infty_c(\tilde G(F))\to
I_{ac}(\tilde L(F),\omega)$ and with $I^{\tilde L}_{\tilde M}(\boldsymbol\gamma,\cdot)$
extended to $I_{ac}(\tilde L(F),\omega)$.

## The Lean setting

As in `CompactTheta`, `ι` is a finite partially ordered set, the twisted Levi
spaces containing $\tilde M$, and `A G : Tests` is the system of test
functions and orbital forms of $\tilde G$, with quotient `(A G).Q` the space
$I(\tilde G(F),\omega)$ and passage to classes `(A G).classOf`. The entries
`C.cφ L G` of `C : CompactSystem A` are the compact maps
${}^c\phi^{\tilde G}_{\tilde L}$, zero when $\tilde L\not\subset\tilde G$.

* `J G : (A G).Test →ₗ[ℂ] ℂ` is $f\mapsto J^{\tilde G}_{\tilde M}(\boldsymbol\gamma,f)$.
* `cI : Row A ℂ` gives linear forms `cI G` on `(A G).Q`, the forms
  ${}^cI^{\tilde G}_{\tilde M}(\boldsymbol\gamma,\cdot)$. The hypothesis
  `C.Recursion J cI` reads `cI G (classOf f) = J G f - ∑_{L < G} cI L (C.cφ L G f)`.
  It is exactly (1), with the ω-equivariance built in. `CompactThetaStatement`
  (with target `ℂ`) asserts that at most one row satisfies it, and that
  `C.compactTheta J` satisfies it when `J` obeys the conjugation and density
  inputs `Conjugation` and `Density`. The two statements below take any row
  satisfying (1), so they concern ${}^cI$ itself.

`saturation M Ω` is `{m • y | m ∈ M, y ∈ Ω}` for an action of a group `M` on
`X`. With `X` $=\tilde M(F)$ and the conjugation action of $M(F)$ it is
$\Omega^M$. For a type `Γ` of distributions with supports `supp γ ⊆ X` and a
family `F γ` of functions on `E`, `SupportedOnCompact M supp F` says that for
every `e : E` there is a compact `Ω ⊆ X` with `F γ e = 0` for each `γ` such that
`supp γ` and `saturation M Ω` are disjoint.

## `SupportStatement` (assertion (2))

Here `J γ G` and `cI γ G` depend on `γ : Γ`, and `C.Recursion (J γ) (cI γ)`
holds for every `γ`. The hypothesis is that each `J · G` is
`SupportedOnCompact` on test functions, which is the property of
$J^{\tilde G}_{\tilde M}$ quoted in the proof of (2). The conclusion is that
each `cI · G` is `SupportedOnCompact` on `(A G).Q`. For the top `G` this is (2);
the statement asserts it at every level of `ι`, as the induction in the source
does.

## `LinkStatement` (assertion (3))

Here $\boldsymbol\gamma$ is fixed. The additional data are:

* `V L`, the almost compact quotient $I_{ac}(\tilde L(F),\omega)$;
* `φ L G : (A G).Test →ₗ[ℂ] V L`, Arthur's map $\phi^{\tilde G}_{\tilde L}$, zero
  when ¬ `L ≤ G`;
* `θ L : Row A (V L)` with `C.Recursion (φ L) (θ L)`, i.e. VIII.1.5(1) for the
  bottom Levi $\tilde L$:
  `θ L G (classOf f) = φ L G f - ∑_{K < G} θ L K (C.cφ K G f)`. Its entries are
  ${}^c\theta^{\tilde G}_{\tilde L}$. The source sums over $\tilde K\in\mathcal
  L(\tilde L)$, $\tilde K\neq\tilde G$; the terms with $K$ not above $L$ vanish
  here because `θ L K` is zero for such `K`, which follows from the recursion and
  the zero entries of `φ L` by induction on `K`;
* `I L : V L →ₗ[ℂ] ℂ`, the form $I^{\tilde L}_{\tilde M}(\boldsymbol\gamma,\cdot)$ on
  $I_{ac}(\tilde L(F),\omega)$, with `J G f = ∑_{L ≤ G} I L (φ L G f)`. When
  `φ G G f` is the class of `f`, as $\phi^{\tilde G}_{\tilde G}$ is in the source,
  this is the defining recursion of II.1.6 with the term $\tilde L=\tilde G$
  moved to the right.

The conclusion is `cI G x = ∑_{L ≤ G} I L (θ L G x)` for every class
`x : (A G).Q` and every `G`, i.e. (3), the sum being over
$\mathcal L^{\tilde G}(\tilde M)$.

The expected proof follows the source: the row
`G ↦ ∑_{L ≤ G} (I L).comp (θ L G)` satisfies `C.Recursion J`, by the recursion
for each `θ L`, the hypothesis on `J` and an exchange of the two finite sums;
two rows satisfying the same recursion agree, by well-founded induction on the
finite order and surjectivity of `classOf`. Assertion (2) follows by
well-founded induction from (1), taking for `Ω` the union of the compact set for
`J γ G f` and the finitely many compact sets for the terms `cI γ L (C.cφ L G f)`,
`L < G`.

## Scope

`CompactWeightedStatement` is the conjunction of the two statements. The module
does not construct $J^{\tilde G}_{\tilde M}$, the maps
${}^c\phi^{\tilde G}_{\tilde L}$ and $\phi^{\tilde G}_{\tilde L}$, or the forms
$I^{\tilde L}_{\tilde M}$ on a reductive group, and it does not state the
compatibility of ${}^cI$ with induction mentioned in the source.
