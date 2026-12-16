# Orbit coordinates on the fixed dual Levi center

`Langlands.Endoscopy.Nonstandard.DualCenterData.orbitCoordinates` proves
`OrbitCoordinatesStatement` in the [simple coroot model](DualCenterCoefficient.md).
Write $\pi:I\to\Omega$ for `D.orbit` and $L$ for `D.levi`. In `D.fixedCenter`
a function $z:I\to\mathbb C^\times$ is invariant under the action of $\Gamma$
and equals one over $L$. Each orbit outside $L$ therefore supplies just one
free coordinate, regardless of the number of labels in the orbit.

By `D.onto` choose a representative $r(u)$ with $\pi(r(u))=u$ for each
$u\in\Omega$. The forward map `read` sends $z$ to the function
$u\mapsto z(r(u))$ on $\Omega\setminus L$. It preserves multiplication
because multiplication is pointwise. If $\pi(i)\notin L$, `D.same` gives
$\gamma$ carrying $i$ to $r(\pi(i))$. Invariance gives the evaluation law
$$
  (\operatorname{read} z)(\pi(i))=z(\gamma i)=z(i).
$$
Thus the local lemma `read_apply` identifies the coordinate at every label
in the orbit, independently of the choice of representative.

For the inverse, `fill` extends a function $t$ on $\Omega\setminus L$ by
one on $L$, and `extend` pulls this function back along $\pi$. The result
belongs to `D.fixedCenter` since `D.same` gives $\pi(\gamma i)=\pi(i)$
and `fill` enforces the Levi condition. Extending `read z` recovers $z$
on the Levi by that condition and elsewhere by `read_apply`. Reading
`extend t` recovers $t$ since $\pi(r(u))=u$ and each input $u$ lies outside
$L$. These inverse laws also cover $L=\Omega$, when the only fixed-center
element is the constant function one.
