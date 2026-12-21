# Central translations in a fibre of conjugacy classes

James Arthur, *A stable trace formula II. Global descent formulas*
(`arthur-stable-trace-formula-II`), §1 p. 8, takes a central induced torus
in each component. On p. 13 the subgroup $Z(F,\widetilde c)$ stabilizes a
rational conjugacy class over a class in the quotient. The stable calculation
in §2 p. 27 uses a geometric conjugator. We isolate the algebraic actions
before restricting translations by boundedness away from a set of places.

## Rational lifts

For a field $F$, `CentralQuotient i q` describes a sequence
$$
1\longrightarrow Z\xrightarrow{i}G\xrightarrow{q}Q\longrightarrow 1
$$
with $G,Q$ connected reductive, $Z$ induced, $i$ closed and central, and
$q$ an fppf quotient by the subgroup represented by $i$. The derived group
need not be simply connected. In particular any $z$-extension supplies this
structure by `CentralQuotient.ofZExtension`.

`CentralQuotient.surjective` specializes
`GroupScheme.inducedTorusQuotientPointSurjectivity` to the field itself and
transports from affine points to sections. The kernel on sections follows
from the all-test kernel condition. Thus if $q(x)=q(y)$, there is a unique
$z\in Z(F)$ such that $x=i(z)y$, by applying the kernel description to
$xy^{-1}$ and using monicity of $i$.

For `same_class_iff`, lift a rational conjugator for the two images to an
element $g$ of $G(F)$. Then $gxg^{-1}y^{-1}$ belongs to the kernel. Conversely,
if $x$ is conjugate to $i(z)y$, applying $q$ gives conjugate images.
Consequently the rational lifts of a rational conjugacy class form one
orbit under $Z(F)$.

## Stabilizers

`classStabilizer` is the subgroup of $Z(F)$ consisting of $z$ for which
$g^{-1}xg=i(z)x$ for some $g\in G(F)$. Products of witnesses, in the same
order, witness products of translations because $i$ is central. Inversion
of a witness handles the inverse translation. `mem_classStabilizer` identifies
this condition with equality of the two conjugacy classes.

`extendedClassStabilizer` takes the inverse image of that subgroup after
base change along $L/F$. Naturality of scalar extension identifies the
condition with conjugacy over $L$ of $x$ and $i(z)x$. The translating element
is still rational over $F$. Any rational conjugator extends, giving
`classStabilizer_le_extended`. For $L=\overline F$ this is a geometric
condition. Its application to stable conjugacy requires the relevant
comparison with stable conjugacy. The boundedness and character conditions
of §2 are separate from these group calculations.
