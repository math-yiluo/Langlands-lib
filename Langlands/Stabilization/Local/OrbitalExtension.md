# Almost compact orbital classes and extension by height

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.4(5)–(6), printed pp. 943–944 (PDF pp. 383–384), extend the compact
map by height slices. `OrbitalChart.OrbitalExtensionStatement` isolates the
extension argument, including its hypothesis on levels from the proof of
VIII.1.3.

## The two orbital quotients

Let $M$ be a totally disconnected locally compact Hausdorff group with a
`HeightChart` $D$ with values in $B$. An `OrbitalChart` specifies a frame
for the Haar line, an indexed family of distributions $O_i$ on compact
tests, and a height $h_i\in B$ for each. The required support law is
$$
 O_i((b\circ D.\mathrm{height})\varphi)=b(h_i)O_i(\varphi).
$$
For orbital integrals this comes from constancy of height on the orbit.
The construction uses this law as a hypothesis and allows any such family.

`compact` and `almost` are `Endoscopy.SimultaneousTransfer.Tests`. Their
quotients by the joint kernel of the orbital forms represent $I$ and
$I_{ac}$ in the chosen measure coordinates. On almost compact tests the
orbital value at $i$ uses the compact slice of height $h_i$. `ofCompact`
embeds the first quotient in the second. For $x\in I_{ac}$ the compact
class `component` at $y$ has value $1_{h_i=y} O_i(x)$ at $i$.

## Extension criterion

Write $C$ for the ambient chart on $G$, with heights in $A$, and $p:B\to A$
for projection of heights. Suppose $T:C_c^\infty(G)\to I(M)$ is linear and
satisfies two conditions.

* `UniformLevel` requires that for each compact open $K$ of $G$ some
  compact open $L$ of $M$ works for all $K$-bi-invariant inputs. Each
  corresponding output has an $L$-bi-invariant compact representative.
* `RespectsHeight` requires that multiplying the input by $b$ of ambient
  height multiplies the output at $i$ by $b(p(h_i))$ for every $b$.

There is a unique linear $U:C^\infty_{ac}(G)\to I_{ac}(M)$ agreeing with
$T$ via `ofCompact` and satisfying the same multiplier law. `IsExtension`
expresses that law using a pair of almost compact tests related by the
multiplier. `HeightChart.AlmostCompactStatement` guarantees existence of
the multiplied test. The criterion applies to the compact map once its two
hypotheses have been verified.
