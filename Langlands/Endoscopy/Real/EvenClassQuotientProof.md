# The central relation in class coordinates

`Langlands.Endoscopy.Real.evenClassQuotient` proves
[`EvenClassQuotientStatement`](EvenClassQuotientStatement.md). The same
vector controls both descent tests. Its coordinate at a class is the
number of occurrences in that class, reduced modulo two.

## The full quotient

Write $k=\mathbf F_2$, $A=k^\iota$ for the occurrence space, $V=k^{F.\mathrm{Class}}$
for the class space and $c=F.\mathrm{collapse}$. Let $A^0$ be the pair
relations, $z$ the all-ones vector and $R=A^0+kz$. By
[`Packet.collapse`](../Packet/CollapseProof.md), $\ker c=A^0$ and
$E([x]_{A^0})=c(x)$ defines an equivalence $A/A^0\simeq V$. Thus every
class vector has the form $c(x)$. The same module proves

$$
c(z)=m=F.\mathrm{classParity},\qquad d(c(x))=F.\mathrm{det}(x),
\quad d=F.\mathrm{classDet}.
$$

In particular $d(m)=0$ by the hypothesis on $z$. Compose $E^{-1}$ with
`Submodule.factor` for $A^0\subseteq R$ to obtain the surjection
$P:V\to A/R$. On representatives $P(c(x))=[x]_R$, so the determinant
$\bar d=F.\mathrm{evenDet}$ satisfies $\bar d P=d$.

If $P(c(x))=0$, then $x\in R$. Write $x=a+tz$ with $a\in A^0$ and
$t\in k$. Applying $c$ gives $c(x)=tm$, which is either zero or $m$.
Conversely $P$ kills both vectors since it is linear and $z\in R$.

## Restricting to determinant zero

The restriction $\ker d\to\ker\bar d$ of $P$ is onto. Indeed, any
preimage $x$ of a vector $y\in\ker\bar d$ satisfies $d(x)=\bar d(y)=0$.
By [`Packet.evenComparison`](../Packet/EvenComparison.md) there is an
equivalence $D:F.\mathrm{SOEven}\simeq\ker\bar d$ whose underlying map
is `evenMap`. Composing the restriction with $D^{-1}$ gives $P_0$.
Applying $D$ to $P_0(x)$ recovers $P(x)$ as an element of the determinant
kernel. Injectivity of $D$ and equality of subtype elements on their
underlying vectors therefore give the same kernel test for $P_0$.

## Descent of characters

The lemma `descends_iff_of_kernel` applies to either surjection $q$.
If $\chi$ factors through $q$, it takes the value one at $m$ because
$q(m)=0$. Conversely, suppose $\chi(m)=1$. For $q(x)=q(y)$ the difference
$x-y$ is zero or $m$, so

$$
\chi(x)=\chi((x-y)+y)=\chi(x-y)\chi(y)=\chi(y).
$$

`Function.factorsThrough_iff` now gives a function $f$ with $f(q(x))=\chi(x)$.
Evaluating at $q(0)$ proves $f(0)=1$. Writing two target elements as $q(x)$
and $q(y)$ by surjectivity and evaluating at $q(x+y)$ proves the character
law. This supplies the `AddChar` required by `CharacterDescends`.

If $m=0$, every character descends. The argument allows the empty family
and uses no surjectivity assumption on the determinant.

## Source and scope

The occurrence relations and the two even orthogonal presentations come
from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3,
§1.5, pp. 20–21. The descent tests are consequences in finite linear
algebra for comparing component labels in Appendix E.1, pp. 196–197.
Identifying the presentations with geometric component groups is separate.
The source is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
