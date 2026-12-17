# The image of the transfer by descent along the Levi filtration

`Langlands.Endoscopy.SimultaneousTransfer.filteredImage` proves
[`FilteredImageStatement`](Filtration.md#three-reductions): for a
[fixed-measure diagram](../SimultaneousTransfer.md) $D$ with Levi layers $L$,
source grading, target leading terms, proper cuspidal lifting, a comparison
of a top map $T$ with an extended map $U$, and the inclusion of the stable
cuspidal target in the image of the cuspidal space under $T$, the range of
$T$ equals the projected simultaneous subspace `D.projected`.

This is the image part of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, Proposition I.4.11(i), pp. 95–96, in the form of
the argument of I.4.12, pp. 96–97
(`moeglin-waldspurger-2016-twisted-stabilization-1`). There the transfer is
compatible with the filtrations by Levi degree, the graded source is the sum
of invariant cuspidal spaces (I.4.12 (1)), the graded target is contained in
the corresponding sum of fixed stable cuspidal spaces (I.4.12 (2)), and
surjectivity on each graded piece gives surjectivity of the transfer. The
Lean proof makes this descent explicit by induction on the degree bound. It
uses only the lifting field `lift` of `SourceGrading`, the inclusion
`TargetLeading` and the lifting `ProperLifting`. It does not use the fields
`leading` and `detect` of `SourceGrading`, proper detection or coverage.

## Notation

For a source class $x$, $U x$ is a family indexed by the extended pairs, and
$T x$ is indexed by the elliptic data. For a simultaneous family $y$, write
$\bar y$ for `D.forgetLevis y`, its family of top coordinates
$(y_{\mathrm{top}(e)})_e$. By definition, `D.projected` is the set of the
$\bar y$ with $y \in$ `D.simultaneous`.

## Auxiliary lemmas

The proof is split into the following lemmas of the namespace
`Langlands.Endoscopy.SimultaneousTransfer.Layers`.

* `Comparison.mem_simultaneous`: under a comparison, $U x$ is simultaneous
  for each source class $x$. By `Comparison.top`,
  $U x_{\mathrm{top}(e)} = (T x)_e$. The entries are fixed by
  `Comparison.invariant`. The relevant and irrelevant restriction equations
  of `Diagram.simultaneous` become `Comparison.relevant` and
  `Comparison.irrelevant` after this rewriting.

* `Comparison.range_le`: the range of $T$ lies in `D.projected`. Indeed
  $T x = \overline{U x}$ by `Comparison.top`, and $U x$ is simultaneous by
  the previous lemma. This is the forward inclusion, also stated in MW
  I.4.11, p. 96: the image of the extended transfer lies in
  $I^{\mathcal E}_+$.

* `forgetLevis_mem_cuspidalTarget`: if $y$ is simultaneous and satisfies
  `targetBelow 0`, so that all of its proper coordinates vanish, then
  $\bar y$ lies in `D.cuspidalTarget`. Fix an elliptic index $e$. The entry
  $y_{\mathrm{top}(e)}$ is fixed because $y$ is simultaneous. For a relevant
  occurrence $r$, the restriction equation gives
  $R_{e,r}(y_{\mathrm{top}(e)}) = y_{\mathrm{pair}(e,r)}$. The field
  `Layers.proper` says that the label of $\mathrm{pair}(e,r)$ is
  `some p` for a proper Levi $p$, and `targetBelow 0` kills this coordinate
  since $0 \le$ `degree p`. The irrelevant auxiliary restrictions vanish by
  the third condition of `Diagram.simultaneous`. Hence
  $y_{\mathrm{top}(e)}$ lies in `D.stableCuspidal e ⊓ D.fixed (D.top e)`
  for every $e$.

* `exists_sub_targetBelow` (the descent step): if $y$ is simultaneous and
  satisfies `targetBelow (n+1)`, then there is a source class $x$ such that
  $y - U x$ satisfies `targetBelow n`. The proof follows I.4.12 on the
  graded piece of degree $n$.
  1. By `TargetLeading`, for each representative $p$ of degree $n$
     (an element of `AtDegree n`) and each pair $i$ in `Fiber p`, the entry
     $y_i$ lies in `stableCusp i`. It is also fixed, since $y$ is
     simultaneous.
  2. `ProperLifting`, applied to $p$ (a representative by the definition of
     `AtDegree`) and the family $(y_i)_{i \in \mathrm{Fiber}(p)}$, gives an
     invariant cuspidal class $a_p \in$ `cusp p` whose individual transfers
     are $\mathrm{transfer}_{p,i}(a_p) = y_i$ for all $i$ in the fiber. The
     choice is made for all $p$ of degree $n$ at once with `choose`.
  3. The field `lift` of `SourceGrading` gives a source class $x$ with
     `sourceBelow (n+1) x` and constant terms $c_p(x) = a_p$ for every
     representative $p$ of degree $n$.
  4. Let $p$ be proper with $n \le \deg p$, and let $i$ have label
     `some p`. By `Comparison.levi`,
     $(U x)_i = \mathrm{transfer}_{p,i}(c_p(x))$, so it suffices to show
     $y_i = \mathrm{transfer}_{p,i}(c_p(x))$. If $n+1 \le \deg p$, then
     $c_p(x) = 0$ by `sourceBelow (n+1) x`, and $y_i = 0$ by
     `targetBelow (n+1) y`. If $\deg p = n$, then $p$ is a representative
     by `Layers.representative`, so $p$ defines an element of
     `AtDegree n`; then $c_p(x) = a_p$ and
     $\mathrm{transfer}_{p,i}(a_p) = y_i$ by step 2.

* `forgetLevis_mem_range`: for every $n$, if $y$ is simultaneous and
  satisfies `targetBelow n`, then $\bar y$ lies in the range of $T$. The
  proof is by induction on $n$.
  - For $n = 0$, $\bar y$ lies in `D.cuspidalTarget` by
    `forgetLevis_mem_cuspidalTarget`, hence in the image of `D.cuspidal`
    under $T$ by hypothesis, and so in the range of $T$
    (`LinearMap.map_le_range`).
  - For $n+1$, the descent step gives $x$ with $y - U x$ in
    `targetBelow n`. The family $y - U x$ is simultaneous, as a difference
    of simultaneous families (`Comparison.mem_simultaneous`). By the
    induction hypothesis $\overline{y - U x} = T x'$ for some $x'$. Since
    `D.forgetLevis` is linear and $\overline{U x} = T x$,
    $$\bar y = \overline{y - U x} + \overline{U x} = T x' + T x = T(x' + x).$$

## The theorem

`filteredImage` proves the equality by antisymmetry. The inclusion of the
range of $T$ in `D.projected` is `Comparison.range_le`. Conversely, an
element of `D.projected` has the form $\bar y$ with $y$ simultaneous. The
field `bounded` of `Layers` gives $N$ with $\deg p < N$ for every proper
$p$, so `targetBelow N y` holds vacuously, and `forgetLevis_mem_range` at
$N$ puts $\bar y$ in the range of $T$.

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
