# Haar measures normalized by logarithmic boxes

This module proves the abstract measure theory behind the normalization of
Haar measures on positive split centres by integral bases of character
lattices. That normalization is Labesse, *Nombres de Tamagawa des groupes
réductifs quasi-connexes* (2001), §1.2, used in Labesse, *Stable twisted trace
formula: elliptic terms* (2004), §V.1. Nothing in the module is specific to
algebraic groups.

## Setting

Let $X$ be an abelian group and $P$ a group with a topology.

* `basisMap χ` is the additive map $(b,t)\mapsto \sum_j b_j\chi_j + t$ from
  $\mathbb Z^n\times X_{\rm tors}$ to $X$. `IsBasis χ` says that this map is
  bijective, i.e. $\chi_1,\dots,\chi_n$ lift a basis of $X/X_{\rm tors}$.
  `coord`, `decompose`, `coord_basis`, `apply_eq_sum` and `coordFunctional`
  give the integral coordinates, the fact that a real additive map is
  determined by its values on such a basis (`map_torsion`: it vanishes on
  torsion), and the functional with prescribed values on the basis.
* `IsLogChart L`, for $L : P\to \operatorname{Hom}(X,\mathbb R)$, says that $L$
  is bijective, carries multiplication to addition, and induces the topology of
  $P$ from the topology of pointwise convergence. For a positive split centre,
  $L$ is the character logarithm $a\mapsto (\chi\mapsto\log|\chi(a)|)$.
* `box L χ` is the half-open box $\{a : 0\le L(a)(\chi_j)<1 \text{ for all } j\}$.
* `lattice hL` is the subgroup $\{a : L(a)(x)\in\mathbb Z \text{ for all } x\}$.
  It is defined without a basis.

## Results

For a basis $\chi$ modulo torsion, `chart hL h` is the homeomorphism
$P\to\mathbb R^n$, $a\mapsto (L(a)(\chi_j))_j$. It carries multiplication to
addition (`chart_mul`), and the box to the unit cube $[0,1)^n$
(`preimage_box`). The lattice is countable (`countable_lattice`), and $P$ is a
topological group (`IsLogChart.isTopologicalGroup`).

`isFundamentalDomain_box` proves that every such box is a fundamental domain
for the translation action of the lattice, for any measure. The translate
$g a$ with $L(g)(\chi_j) = -\lfloor L(a)(\chi_j)\rfloor$ lies in the box, and
the lattice element is unique. So `measure_box_eq` gives every box of every
basis modulo torsion the same mass for a left-invariant measure. This uses
Mathlib's `IsFundamentalDomain.measure_eq`. Two bases may have different
lengths here; when both exist the lengths agree, but the proof never needs that.

The pushforward of Lebesgue measure under the inverse chart is a Haar measure
(`isHaarMeasure_map_chart_symm`). It is invariant because the chart is a group
isomorphism onto $\mathbb R^n$, and its box has mass one
(`map_chart_symm_box`). `existsUnique_haar` follows: for every
$c\in(0,\infty)$ exactly one Haar measure on $P$ gives the box of every basis
modulo torsion mass $c$. Existence scales this pushforward by $c$. Uniqueness
follows from Mathlib's uniqueness of Haar measure up to a scalar
(`Measure.isMulLeftInvariant_eq_smul`), with local compactness and second
countability transported through the chart.

## Transport and finite generation

`torsionEquiv` and `IsBasis.map` show that an additive isomorphism
$\varphi : X\cong Y$ preserves torsion subgroups and bases modulo torsion.
`preimage_box_of_log` says that a map $\psi : Q\to P$ with
$L(\psi q)(x) = L'(q)(\varphi x)$ pulls the box of $\chi$ back to the box of
$\varphi\circ\chi$.

When $X$ is a finitely generated $\mathbb Z$-module, `finite_torsion` shows the
torsion subgroup is finite, and `exists_isBasis` shows a basis modulo torsion
exists. It lifts a basis of the free quotient $X/X_{\rm tors}$, which Mathlib's
`Module.basisOfFiniteTypeTorsionFree'` provides.
