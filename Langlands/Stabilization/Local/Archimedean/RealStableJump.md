# The stable jump at a real root

`RealStableJumpStatement` gives a chart version of the proposition in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.4.2, pp. 1027–1043, conditional on the ordinary jump theorem, the wall
averaging and calculus results, and the data below. The intended setting is
the quasisplit inner case of that section.

For a fixed test function, `StableWall.I` represents the stable weighted
orbital function for the smaller Levi. `L` and `K` represent the larger
Levi function on the split and compact Cartans. The finite group `T`
represents the quotient of the root kernel in the fixed dual Levi centre
by the fixed dual centre of the larger Levi on p. 1027. Write
$j=|T|^{-1}$ and $b=2\pi i|\check\alpha|$. Then `modified` is

$$ I(X)+j|\check\alpha|\log|\alpha(X)|\,L(X). $$

For each symbol the split derivative of this function and the corresponding
compact derivative of $K$ have right and left limits. The split limits
coincide for even symbols. For odd symbols their difference is $bj$ times
the right compact limit and $-bj$ times the left compact limit.
Surjectivity of the Cayley equivalence covers every compact symbol.

## Inputs to the induction

`InductionData` requires a chart at every row. The rank function `dim`
strictly decreases on the proper endoscopic terms. All rows use the same
number of split coordinates, with the auxiliary central directions removed
as on pp. 1030–1031. The coordinates, group indices and orbital functions
are inputs to the result. It does not construct a chart from a group.

* `OrdinaryFibre` uses split coordinates transported by conjugation. Each
  $y$ has $2^{c(\eta[y])}$ compact lifts with separate Cayley transforms,
  compact directions and functions. `Arthur` supplies the external
  boundary formula and normalization comparison of `RealOrdinaryJump` for
  each lift. The split function and symbol are common to its fibre.
* `Chart.Split` includes regularity, the unmodified stable recursion (3),
  equality of the transported roots and coroot lengths, and the parity
  and differential transport rules of IX.3.1 used before (10). The smooth
  term collects parameters failing the root condition, using equisingular
  descent of MW V.1.4 (2). `weight` combines the endoscopic coefficient
  with $\tau(s;X)$. Its value at the wall occurs in the transported
  derivative. The index set `S` omits the identity.
* `Chart.Transfer` supplies the two single-coset evaluations. In each,
  `block` sums the proper terms with image $t$ and the possible identity
  summand is displayed separately. `logarithm` is (9) with that summand
  restored. `compact` is the evaluation just before (15), using (11)–(14)
  and the split-fibre description in (16)–(18). Split lifts have ratio
  one. The other terms, indexed by `Z`, still carry their ratios. The
  component-group and pairing data of `WallPairing` are required for each
  of them. The evaluations use the index comparison (4), (8), MW V.1.13
  on equisingular transfer and MW V.4.1 (1) on factor descent. These
  geometric identifications and evaluations remain hypotheses.
* `Chart.CompactRegular` supplies continuous extensions on the two
  chambers for compact derivatives as in the appeal to MW V.1.4 (2) and
  regularity of stable orbital integrals on p. 1034. It imposes no
  relation between the two values at zero.

The conclusion uses the actual partial differential operators from
`SingularDerivativeBound`. Neither the modified recursion (10) nor the
summed compact comparison (20) is an input.
