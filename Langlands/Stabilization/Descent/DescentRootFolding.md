# Integral comparison of the signed orbit systems

`DescentRootFoldingStatement` isolates the orbit calculation underlying
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.1, pp. 376–378. Compare Waldspurger, *L'endoscopie tordue
n'est pas si tordue*, 2006 manuscript, §3.3, pp. 26–28 and 32. We take
$R(s,t)$ first and $R(t,s)$ second, reversing the order of the two
systems in the latter comparison. The statement concerns geometric
lattices over a field of characteristic zero. It does not require
rational descent, a choice of covers or a nonstandard triple.

## The orbit calculation

`Fold` specifies the geometric root datum of an `EndoscopicTorus`, a
point `m` of the coinvariant torus and a character `s` of the lattice
of the simply connected torus. Only the values of `s` on full coroot
orbit sums are used. Let $u$ be the value of `normRoot` on `m`, let
$v$ be this dual value, and put $d=2$ for a multipliable restriction
(type 2) and $d=1$ otherwise. Write $e=-1$ for a restriction with a
half (type 3) and $e=1$ otherwise.

* `left` tests $u=e$ and $v^d=1$. The associated pair `prePair` is
  the restricted root with the coroot orbit sum multiplied by $d$.
* `right` tests $v=e$ and $u^d=1$. Its `endoPair` is the descended
  root sum multiplied by $d$ with the projected coroot.

The fields `pre` and `endo` of `Fold.Laws` say that equality of each
kind of pair detects exactly the twist orbits. `stable` gives invariance
of both tests, the period and the doubling factor. `forward` and
`backward` require a partner for every selected lift in either direction.
`Matched` uses equality of lifts in the unchanged case and equality up
to doubling of restrictions in the other cases. `unique` identifies the
resulting orbits in both directions. It does not require a unique choice
of absolute lift.

## Integral maps

`project` is the inclusion from the fixed torus in the simply connected
cover followed by the map to the ambient torus and projection to the
coinvariants. `restrict` pulls characters back along this chain. For a
matched pair $a,b$ the field `compare` asserts that
\[
  k=|\langle\theta\rangle a|\,d(b)>0,\qquad
  \operatorname{project}(\mathrm{prePair}(a)_2)=k\,\mathrm{endoPair}(b)_2,
  \qquad
  \operatorname{restrict}(\mathrm{endoPair}(b)_1)=k\,\mathrm{prePair}(a)_1.
\]
Thus $k$ uses the period on the first side even when the second lift
has a different period. The separate field `sum` expands the first
Cartan pairing as a sum of ambient Cartan integers with the doubling
factor of the **coroot** being expanded.

The statement packages the consequences expected from the orbit
identities of `RootOrbit` and their torus interpretation in
`EndoscopicRootsTwist` and `EndoscopicRootsSystems`. In particular the
root with doubled restriction has half the period and the same orbit
sums (`per_c`, `N_c`, `Nc_c`). This accounts for the crossed cases
$u=1,v=-1$ and $u=-1,v=1$ as well as for the factor in `compare`.
The module states the comparison and does not prove it.
