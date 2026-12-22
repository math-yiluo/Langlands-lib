# Extension of compact theta to almost compact orbital classes

The last paragraph of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VIII.1.5, p. 946, asserts that the map extends to
almost compact tests and factors through their orbital quotient. The
multiplier law of VIII.1.6(3), p. 948, determines this extension uniquely.
`LeviChart.CompactThetaExtensionStatement` gives the extension and the
control of levels needed to construct it.

`LeviChart` bundles a totally disconnected locally compact Hausdorff group
with height and orbital charts. Use the group coordinates of the twisted
space and a fixed Haar frame as in `OrbitalExtension`. The heights for $M$
project to those for $G$ by $p$. The first part, `ExtensionStatement`, takes
a linear map $T$ from the compact orbital quotient of $G$ to the almost
compact orbital quotient of $M$. It assumes the following on compact tests.

* Each input level determines one output level at which all the image
  classes have almost compact representatives (`UniformAlmostLevel`).
* Multiplying a test by $b$ of its height multiplies the image orbital value
  at $i$ by $b(p(h_i))$, where $h_i$ is the height of $i$ (`AlmostHeight`).

There is a unique linear map $U$ on almost compact orbital classes extending
$T$ with this multiplier property. At each orbit $i$ it satisfies

$$
 \operatorname{ev}_i(Ux)=
 \operatorname{ev}_i(T(\operatorname{component}_{p(h_i)}x)).
$$

The second part, `RecursionExtensionStatement`, applies to a row satisfying
VIII.1.5(1) on a finite poset of Levi charts. The height projections must
compose along chains from $M$. The two properties just listed are inputs
for the ordinary $\phi$ of local weighted character theory. For each proper
compact map use the compact-output level bound of VIII.1.3 and the height
identity of VIII.1.4(5). Then the recursive row itself satisfies both
properties, and each entry has the unique extension. The existence of the
compact-input row is treated in `CompactTheta`. Identifying the ordinary
and compact map inputs on reductive groups is separate from this implication.
