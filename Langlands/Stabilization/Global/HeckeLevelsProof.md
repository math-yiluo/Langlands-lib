# Finite levels of the global Hecke module: proof

`Langlands.Stabilization.Global.heckeLevels` proves
[`HeckeLevelsStatement`](HeckeLevels.md), the test-function side of the direct
limit in Arthur, *The Endoscopic Classification of Representations*, §3.3,
p. 139. Fix Hecke data $D$ for an affine group scheme $G$ over a number field
$F$, open subgroups $L_v$ at the finite places, and write $K^S$ for
`CanonicalSelectedTrace.outside L S`: the adelic points with trivial infinite
component, trivial coordinates at the finite places of $S$ and coordinates in
$L_v$ at the other finite places. Write $\mathcal H_S$ for `D.atLevel L S`, the
tests of `D.space` invariant under left translation by $K^S$ and under right
translation by $\theta(K^S)$. The only hypothesis is `D.CompatibleLevels L`: a
finite set $S_0$ of finite places such that the finite projection of $K^{S_0}$
lies in the compact open group $K_f$ of $D$.

## Monotonicity

`HeckeData.atLevel_mono`. If $S\subseteq T$ then $K^T\subseteq K^S$
(`outside_antitone`, from the module `HeckeVisibility`): a point of $K^T$ is
trivial on $S$, and at a place of $T\setminus S$ its coordinate is $1\in L_v$.
Invariance under $K^S$ therefore implies invariance under $K^T$, so
$\mathcal H_S\subseteq\mathcal H_T$.

## Uniformity for a fixed bound

`HeckeData.eventually_bounded_atLevel` proves that for a fixed bound $b$, with
open subgroup $L_b\le K_f$, every sufficiently large finite set $T$ (for the
filter `atTop` of finite sets of finite places) satisfies both conclusions of
the second assertion. The threshold depends only on $D$, $L$, $S_0$ and $L_b$,
not on the test function.

* Let $C$ be the image of $K_f$ under the inclusion `ofFinite` of the finite
  adelic group into the adelic group. It is compact, since $K_f$ is compact
  (`D.compact_finite`) and `ofFinite` is continuous. Let $U$ be the preimage of
  $L_b$ under the finite projection `finite`. It is open and contains $1$.
* `Ordinary.Spectral.eventually_away_mem` applies to $C$ and $U$. It is the
  compactness argument of the statement's Markdown: the points of $C$ outside
  $U$ form a compact set, each of them has a nonidentity coordinate at some
  place by `ext_atPlace`, and a finite subcover by the open sets
  $\{x : x_v\ne1\}$ gives a finite set $W$ of places of $F$ such that every point
  of $C$ that is trivial at all places of a set $V\supseteq W$ lies in $U$.
* Let $T$ contain $S_0$ and the finite places of $W$. Take $k\in K^T$. Its
  infinite component is trivial, so $k$ equals `ofFinite` of its finite
  projection (`ofFinite_eq_pair` and `pair_projections`). Since
  $K^T\subseteq K^{S_0}$, compatibility puts this projection in $K_f$, so
  $k\in C$. The point $k$ is trivial at all infinite places and at the places of
  $T$: by `outside_le_awayPoints` and
  `Ordinary.awaySubgroup_eq_awayPoints` it lies in the away subgroup for the set
  of all infinite places together with $T$, a set containing $W$. Hence
  $k\in U$, that is, the finite projection of $k$ lies in $L_b$.
* If $f$ satisfies `D.HasBound b`, its last two clauses give
  $f(\mathrm{ofFinite}(h)\,x)=f(x)$ and
  $f(x\,\theta(\mathrm{ofFinite}(h)))=f(x)$ for $h\in L_b$. Applied to the
  finite projection $h$ of $k\in K^T$, with $\mathrm{ofFinite}(h)=k$, these give
  the left invariance under $k$ and the right invariance under $\theta(k)$, so
  $f\in\mathcal H_T$ when $f\in$ `D.space`.

In `heckeLevels`, `Filter.eventually_atTop` turns this into a finite set $W'$
such that every $T\supseteq W'$ has both properties. Given the prescribed set
$V$, the set $S=V\cup W'$ contains $V$, and every $T\supseteq S$ contains $W'$.

## Exhaustion

Every element of `D.space` has some bound $b$ (the last clause of the
definition of `D.space`), so by the previous section it lies in some
$\mathcal H_S$ (`HeckeData.exists_atLevel`). Since each $\mathcal H_S$ is
contained in `D.space` by definition, the supremum of the $\mathcal H_S$ is
`D.space`. For a family $\sigma$ of local automorphisms, an element $f$ of
`D.symmetric σ` lies in `D.space`, hence in some $\mathcal H_S$, hence in
$\mathcal H_S\cap$ `D.symmetric σ`. The reverse inclusion is
`inf_le_right`. No compatibility between $\sigma$ and the levels $L_v$ is used.

## Trivial symmetries

Let $\sigma_v$ be the identity at every place. If $y$ has the same coordinate as
$x$ at $v$ and at every place $w\ne v$, then $y$ and $x$ have the same
coordinates at every place, so $y=x$ by `ext_atPlace` and $f(y)=f(x)$. Thus
every element of `D.space` satisfies the symmetry condition, and
`D.symmetric (fun _ => .refl _)` equals `D.space`.

## Declarations

Public: `Langlands.Stabilization.Global.heckeLevels` and the lemmas
`HeckeData.atLevel_mono`, `HeckeData.eventually_bounded_atLevel` and
`HeckeData.exists_atLevel` in the namespace `Langlands.Stabilization.Global`.

## Dependencies

- `Langlands.Stabilization.Global.HeckeLevels` (the statement and
  `HeckeData.CompatibleLevels`), which imports the definitions of
  `Langlands.Stabilization.Global.Hecke`.
- `Langlands.Stabilization.Global.HeckeVisibility`
  (`Langlands.Stabilization.Global.outside_antitone`).
- Through the imports of these two modules:
  `Langlands.Stabilization.Ordinary.Spectral.eventually_away_mem` (module
  `Langlands.Stabilization.Ordinary.Spectral.LevelCoverage`),
  `Langlands.TraceFormula.Ordinary.awaySubgroup_eq_awayPoints` (module
  `Langlands.TraceFormula.Ordinary.OutsideLabel`),
  `Langlands.TraceFormula.TwistedDiscrete.outside_le_awayPoints` (module
  `Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTerm`), and the
  adelic coordinate lemmas `ext_atPlace`, `ofFinite_eq_pair` and
  `pair_projections` of the namespace `Langlands.Global.AdelicGroupPoints`.
