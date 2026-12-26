# The generic summand for a positive-degree residual group: proof

`Langlands.Endoscopy.Tempered.classicalTransfer` proves
[`ClassicalTransferStatement`](ClassicalTransferStatement.md) at all twenty-eight
universe levels. The statement is a conditional form of the product calculation of
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Lemma 6.3.1, pp. 106–107, applied in the tempered setting of
Appendix D.2, pp. 181–182, together with the Whittaker equation of Theorem 1.8.1(1).
The proof assembles results that the Library proves:

* `residualGenericOrbits` (`ResidualGenericOrbitsStatement`),
* `connectedResidualSlot` (`ConnectedResidualSlotStatement`),
* `residualAssembly` (`ResidualAssemblyStatement`) and `residualSlot`
  (`ResidualSlotStatement`),
* `glCycleSource` (`GLCycleSourceStatement`),
* `cycleFactorTransfer` (`CycleFactorTransferStatement`),
* `residualFactorTransfer` (`ResidualFactorTransferStatement`),
* `leviGenericMember` (`LeviGenericMemberStatement`),
* `leviProductTransfer` (`LeviProductTransferStatement`),
* `classicalGenericAction_of_residual` (in `ClassicalGenericActionProof`),
* `Whittaker.bruhatHeredity` (`BruhatHeredityStatement`),
* `genericCoefficient` (`GenericCoefficientStatement`),
* `Classification.standardDescent` (`StandardDescentStatement`).

The module contains two auxiliary theorems, a private identification of Whittaker
spaces, the derivation `classicalTransfer_of_inputs`, and the target theorem.

## Regrouping the occurrence sum

`sum_fixed_tags` from [ClassicalClassesProof](ClassicalClassesProof.md) is a finite identity. Take a family of finite types $K_b$, a
map $\mathrm{tag}$ from the occurrences $(b,k)$ to a finite type $J$, a scalar $z$
and a function $F$ on $J$. Then

$$\sum_d\Bigl(z\sum_b\sum_{k}[\mathrm{tag}(b,k)=d]\Bigr)F(d)
  = z\sum_b\sum_k F(\mathrm{tag}(b,k)).$$

The proof distributes the product over the inner sums, exchanges the sum over $d$
with the sums over occurrences, and evaluates the indicator sum over $d$ at
$d=\mathrm{tag}(b,k)$. Repeated occurrences are kept: a class $d$ is weighted by the
number of occurrences tagged $d$.

## One linear block

`hasCycleBlock_glCycle` takes `GLCycleSourceStatement`, `LeviGenericMemberStatement`
and `CycleFactorTransferStatement` as hypotheses. It also takes a proper Levi $M$ of
$G_0$ with $n\in M.\mathrm{blocks}$, ECR1 in smaller degree, continuity of $\theta_j$
and `HasCycleBlock` for the factor $H_j$. It concludes three things:

* `IsGLCycle` for $(\mu_j,\theta_j,N,\psi,\rho,\mathrm{Match})$,
* the $(N,\psi)$-functionals on $\rho$ form a line,
* every pair with `Match f z` has a test $h$ on $Z_j$ with the same orbital sums
  `factorSum` and $S(h)=z$.

Unpack `HasCycleBlock`: a chart $\alpha:H_j\cong\mathrm{GL}_n(E)^{len+1}$, the source
$\pi$ with Whittaker datum $(U,\chi,\omega)$, the equivalence of
$\tau=\rho\circ\alpha^{-1}$ with the external tensor power of $\pi$, the axis map
from the cycle subgroup to $N$, and the single-block transfer data. Let $\eta$ be
$\theta_j$ conjugated through $\alpha$ and $\delta$ the cycle twist. The shift and
wrap fields of the single-block transfer, rewritten with `cycleShift_castSucc` and
`cycleShift_last`, give the rotation formula: $\eta(x)_k$ equals
$x_{k+1}$ for $k$ not the last index, and $\delta(x_0)$ for the last index. Restricted to
the diagonal and evaluated at the last index, $\eta$ is $\delta$. Hence $\delta$ is
continuous because $\theta_j$ and $\alpha^{\pm1}$ are.

The first part of `LeviGenericMemberStatement` gives that the cycle-subgroup
functionals of $\tau$ form a line. These functionals equal the $(N,\psi)$-functionals
of $\rho$, as submodules of the dual of the common space. One inclusion
precomposes with the axis map. The other uses the inverse of the axis map on the
cycle subgroup. This is the dimension statement. `CycleFactorTransferStatement`, applied
to the single-block transfer data and the continuity of $\delta$, gives the matching
tests, since `Match` is the pulled-back cycle match.

The second part of `GLCycleSourceStatement` gives the cycle data in the power
coordinates for the rotation $\eta$. Composing its chart $\beta$ with $\alpha$ moves
those data to $H_j$. This transports the measure identity, the action formula, the
equivalence, the axes, the characters and the test relation. The two measurable
structures on $\mathrm{GL}_n(E)$ agree because both are Borel. So the two
measure-preserving maps compose.

## The derivation

`classicalTransfer_of_inputs` proves the statement from the seven statements
`ResidualGenericOrbitsStatement`, `ConnectedResidualSlotStatement`,
`ResidualAssemblyStatement`, `GLCycleSourceStatement`,
`CycleFactorTransferStatement`, `ResidualFactorTransferStatement` and
`LeviGenericMemberStatement`, taken as hypotheses. The fixed classes are
$J=\mathrm{FixedClass}\,L\,W_M$. The weight of $d\in J$ is

$$c_d=[\text{index}]^{-1}\cdot\#\{(b,k):\mathrm{tag}(b,k)=d\}.$$

**Preliminaries.** Suppose $a\ne d$ and the external products of $\rho_a$ and
$\rho_d$ were equivalent. Composing with $\alpha$ and with $e_a$, $e_d$ would make
$L.\mathrm{rep}\,a$ and $L.\mathrm{rep}\,d$ equivalent. So the products are pairwise
inequivalent. Each $\theta_i$ is continuous, since $\theta_i(h)$ is the $i$-th
coordinate of $\alpha\,w.\mathrm{levi}\,\alpha^{-1}$ applied to `Pi.mulSingle i h`. For
$i\ne r$ the hypothesis on `pos` at $\langle i,0\rangle$ gives
$n_i\in M.\mathrm{blocks}$. `hasCycleBlock_glCycle` then applies to every cycle
coordinate and every class.

**Levi Whittaker spaces.** The second part of `LeviGenericMemberStatement` is
applied to the chart $\alpha$, the axes, the equivalences $e_a$, the cycle
Whittaker lines just obtained and the residual chart $\beta$. It gives an equivalence
between the $(U_0,\chi_0)$-functionals on $\pi_a$ and the $(U_r,\chi_r)$-functionals
on $\rho^r_a$. It also transfers strong genericity of the selected residual family to
the Levi family $\pi_{\mathrm{pick}(a)}$, with the same labels. Call $a_0$ its unique
generic index, with trivial label. With the one-dimensionality hypothesis on the
residual side, each nonzero Levi Whittaker space has dimension one.

**Labels.** `ResidualGenericOrbitsStatement` applies to the selection. A generic
residual class has trivial connected label. On the identity component, $s$ is a
connected element: for the even orthogonal kind it lies in the family `plus`. On an
outer component, the full residual list is strongly generic.

**Residual factor.** The goal is the normalized comparison for the residual coordinate
required by `classicalGenericAction_of_residual`. That comparison asks for totality of
`Match r`, nonzero weights $c_d$, units $p_d$ and extensions $T_d$ with the weighted
twisted character identity, and $p_dT_d$ fixing every residual Whittaker functional.
After rewriting `Match r` as the residual match, the argument splits into two cases.

* If $\varepsilon=1$, the conjugation hypothesis gives
  $\beta\circ\theta_r=\beta$. `ConnectedResidualSlotStatement` then applies at the
  connected element $s$, with the label $d\mapsto\mathrm{label}(d,s)$, whose generic
  triviality comes from the previous step. It gives the comparison with the weights
  $c_d$. No uniqueness of the generic class in the full list is needed.
* If $\varepsilon\ne1$, `ResidualAssemblyStatement` applies with the detection data
  and the strong genericity of the full list. It gives `IsResidualSlot` with the same
  weights, and `residualSlot` turns this into the comparison.

**Factor matches.** Every `Match i f z` has a test $g$ on $Z_i$ with the same
`factorSum` values and with value $z$ for the weighted characters of the $\tau_{i,b}$.
For $i=r$, `ResidualFactorTransferStatement` applied to $\delta$, $F_r$, $G_r$ and
the residual match gives $g$. The hypotheses on the source and target orbital
sums and the spectral sum translate its conclusion. The source sums use extension to
the coset of $\varepsilon$ after pullback by $\beta$. The target sums use extension
by zero from the connected pair. For $i\ne r$ the third conclusion of
`hasCycleBlock_glCycle` gives $g$. Linearity of the sum of characters rewrites its
value.

**Product identity.** Let $w'$ be a lift compatible with $\theta$ through $\alpha$, with
maps $A'$ satisfying `Defines`. By `sum_tag_occurrences`,
$\sum_dc_d\,\Theta_d=[\text{index}]^{-1}\sum_b\sum_k\Theta_{\mathrm{tag}(b,k)}$ for the
twisted traces $\Theta_d$ of $A'_d$ at a pulled-back test. So `Defines` is the
hypothesis of the second part of `leviProductTransfer`. With the factor matches, it
gives
$\sum_dc_d\,\Theta_d(\alpha^*\bigotimes_if_i)=\prod_iz_i$ whenever
`Match i (f i) (z i)` for all $i$.

**Operators.** `classicalGenericAction_of_residual` is applied to $w$, $A$, the
weights $c$, the residual comparison, the `IsGLCycle` data of the cycle coordinates
and the product identity for $(w,A)$. It gives four conclusions:

* the tensor formula for $A_a$, with the residual unit on the residual factor,
* equality of linear maps for central changes of lift satisfying the product
  identity,
* invariance of the Levi Whittaker functionals under $A_a$,
* fixation of generic summands under the stated analytic hypotheses.

`standardDescent` gives that the residual group is smaller and that each $n_i$ with
$i\ne r$ is less than $G_0$`.degree`.

**Central change of lift.** Let $w'.\mathrm{rep}=w.\mathrm{rep}\,z$ with $z$ in the
center of the Levi, and let $A'$ satisfy `Defines`. Then $w'.\mathrm{levi}=w.\mathrm{levi}$,
because conjugation by $z$ is trivial on the Levi. So $w'$ is compatible with $\theta$,
the product identity holds for $(w',A')$, and the second conclusion applies.

**Generic summands.** Fix the data of the Jacquet comparison and an index $a$ with a
nonzero $(U,\chi)$-functional on $P.\mathrm{ind}(\pi_a)$. `bruhatHeredity` identifies
the Whittaker spaces of $P.\mathrm{ind}(\pi_a)$ and of $P.\mathrm{ind}(w.\mathrm{act}\,\pi_a)$
with the Levi Whittaker spaces of $\pi_a$ and $w.\mathrm{act}\,\pi_a$. The smoothness
of $w.\mathrm{act}\,\pi_a$ on the parabolic follows from that of $\pi_a$ through $A_a$.
Precomposition with $A_a$ (`pullFunctional`) identifies the two Levi Whittaker
spaces. All four spaces therefore have dimension one. With the given Jacquet values and
Whittaker equation, the last conclusion of `classicalGenericAction_of_residual` gives
fixation of the generic summands of the self-maps on the whole fixed family.

**Selection.** For the selected inductions $Y_a=P.\mathrm{ind}(\pi_{\mathrm{pick}(a)})$,
heredity gives a one-dimensional Whittaker space at $a_0$. Uniqueness of the
generic Levi index gives no nonzero Whittaker functional at any other selected index.
The fixation just proved restricts to the selection. `genericCoefficient` then gives
the diagonal scalars, a unique generic occurrence with scalar one, lying over $a_0$
and hence with trivial label, and a nonzero test with operator sum one.

## The target theorem

`classicalTransfer` applies `classicalTransfer_of_inputs` to the Library proofs
`residualGenericOrbits`, `connectedResidualSlot`, `residualAssembly`, `glCycleSource`,
`cycleFactorTransfer`, `residualFactorTransfer` and `leviGenericMember`. Their universe
levels are determined by the hypotheses of `classicalTransfer_of_inputs`.
