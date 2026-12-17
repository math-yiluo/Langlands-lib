# Frobenius classification and the integral component index

`Langlands.Endoscopy.Weighted.integralTwistClasses` proves
[`IntegralTwistClassesStatement`](IntegralTwistClasses.md). Let
$d(y)=\phi(y)^{-1}y$ and write $p(y)=q(d(y))$ for an integral twist.
Put $\delta(c)=c\sigma(c)^{-1}$, the homomorphism `twistChange σ`.
The proof keeps track of the component of the right multiplier. This
lets us compute the double classes and the image of each transported
fixed subgroup from the same criterion.

## Prescribing the right multiplier

For $y,z$ integral twists and $c\in C$, `IntegralTwist.component_iff`
proves

$$
  \delta(c)=p(y)^{-1}p(z)
  \quad\Longleftrightarrow\quad
  \exists a\in I,\quad q(a)=c\quad\text{and}\quad yaz^{-1}\in K^\phi.
$$

Two identities give the implication from right to left. First,
$xz^{-1}$ is fixed precisely when $d(x)=d(z)$ (`fixed_iff`). Second,
for $a\in I$ the identity $d(ya)=\phi(a)^{-1}d(y)a$ and stability of
$I$ show that $ya$ is integral. Equivariance of $q$ and commutativity
of $C$ then give $p(ya)=p(y)\delta(q(a))$ (`translate`).

Conversely, lift $c$ to $a_0\in I$ using `IntegralComponentData.lift`.
The component equation gives $p(x)=p(z)$ for $x=ya_0$. Apply `lift`
again to obtain $s=d(w)\in I\cap Z(K)$ with $q(s)=p(z)$.

The lemma `normalize` applies to any $v$ with $p(v)=q(s)$. Since $s$ is
central, $w\phi(w)^{-1}=s$, hence

$$
 d(w^{-1}v)=\phi(v)^{-1}\phi(w)w^{-1}v=s^{-1}d(v)\in\ker q.
$$

Thus $w^{-1}v$ already solves the defect equation in $K$, as required
by `IntegralComponentData.lang`. It supplies $b\in\ker q$ with
$d(b)=s^{-1}d(v)$. Centrality now gives
$d(vb^{-1})=\phi(b)s\,d(b)b^{-1}=s$.

Applying this calculation to $x$ and $z$ yields $b,e\in\ker q$ with
$d(xb^{-1})=d(ze^{-1})=s$. Therefore

$$
 (xb^{-1})(ze^{-1})^{-1}=y(a_0b^{-1}e)z^{-1}\in K^\phi.
$$

The multiplier $a=a_0b^{-1}e$ still satisfies $q(a)=c$.

## Double classes and the index

By `QuotientGroup.eq`, the images of $p(y)$ and $p(z)$ in
$C_\sigma=C/\operatorname{im}\delta$ agree exactly when the component
equation holds for some $c$. The criterion gives `SameIntegralTwist`
since $yaz^{-1}$ is fixed precisely when $z=gya$ for some fixed $g$,
namely $g=(yaz^{-1})^{-1}$. This proves `class_iff`.

For an exhaustive, separated family $t:Y\to\mathrm{IntegralTwist}$,
separation now gives injectivity of $i\mapsto[p(t(i))]$. Every
coinvariant has a representative in $C$, and `lift` realizes that
representative as $p(y)$. Exhaustiveness gives an index representing
$y$, proving surjectivity. Finiteness of $C$ thus gives finiteness of $Y$.

Set $z=y$ in the criterion. The right side says that $c$ belongs to
$q(I_y)$ for $I_y=\{a\in I:y a y^{-1}\in K^\phi\}$, and the left side
says $c\in\ker\delta$. This is `fixed_image`. Consequently

$$
 [I_y:I_y\cap\ker q]=|q(I_y)|=|\ker\delta|
 =[C:\operatorname{im}\delta]=|C_\sigma|=|Y|.
$$

The first equality uses `Subgroup.relIndex_ker`. The equality between
the kernel order and image index uses `Subgroup.index_range` for the
endomorphism $\delta$ of the finite group $C$. The computation applies
to every integral twist $y$, including those outside the chosen family.
