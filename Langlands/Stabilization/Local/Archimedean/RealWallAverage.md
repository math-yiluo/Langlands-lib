# Averaging transfer factors at a real wall

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.4.2 (15)–(20), pp. 1038–1041, the dual centre contributes
a finite quotient $T=Z(\hat M)^{\hat\alpha}/Z(\hat M^\natural)^{\Gamma_\mathbb R}$,
where $M^\natural$ denotes the larger Levi. In IX.4.5 (14)–(18),
pp. 1057–1059, use the corresponding twisted quotient with
$\hat\alpha^*$ and with fixed points for the twist as well. Its order
is $m$. `wallIndex` is the reciprocal of the order in both cases.
`wallAverage` takes the average over this quotient and over the stable
rows $j$. For the first calculation take just one row.

For representatives coming from the smaller Levi, a ratio independent
of $t$ survives the inner average unchanged. For the other representatives
the calculation uses the inner form of the rank-one centralizer.
`WallPairing` records the following geometric inputs.

* `classOfForm` is the nontrivial class in the pointed cohomology set
  of the adjoint group associated with a nonsplit form. Its pairing
  on the simply connected dual centre detects the trivial class.
* `centre` maps this centre into the central component group `C`.
  Its image lies in the kernel of the map to the torus component
  group in (19). The character of `C` attached to the inner twist
  pulls back to the indicated pairing.
* `u` chooses lifts from the parameter group. Modulo the annihilator
  of this character they give a homomorphism whose image contains
  the image of the kernel. These hypotheses express the lifting
  properties used on pp. 1040–1041.

`WallFactorChart.Paired` uses the factor comparison of III.8.4 as
applied on p. 1059. For each representative outside the lifted Levi
columns it gives the pairing data and expresses each ratio as its
value at the identity times the paired character.
`RealWallAverageStatement` proves vanishing for each such row. Its
`WallFactorProjection` conclusion combines this with the inversion
and central limits in IX.4.4 to identify the full average on the
K-space chart with the indicator of the original representative.

`WallAverageIdentities` also includes the sum following IX.4.2 (9),
p. 1033. Here $O$ is the sum of the larger Levi ordinary values,
$L$ the larger Levi stable value, and $B(t)$ the sum over the
corresponding coset. Given the individual coset evaluations from
larger Levi comparison and stable recursion, the coefficient left
after subtraction is $|T|^{-1}L$.
