# Unitary twisted pullback modulo the centre

`Langlands.Endoscopy.RationalPullback.Central.unitaryAction` proves
[`ActionStatement`](CentralPullbackStatement.md#actionstatement). The formula
comes from C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.5.1, printed pp. 1203–1204
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The proof works with any [compatible datum and section](CentralPullback.md).
It constructs the operators on the entire space of square-integrable section
coordinates, without making a spectral decomposition.

## Descent to the base

Write $Y=\Gamma\backslash G$, $s:Q\to Y$ for the section of $\pi$, and
$p(y)=\chi(c(y))$ for the phase of the factorization $y=s(\pi y)c(y)$.
For a map $F:Y\to Y$ satisfying $F(yz)=F(y)\sigma(z)$ with $\sigma:A\to A$,
apply this identity to the factorization and project. The factor
$\sigma(c(y))$ disappears, giving

$$\pi F(s(\pi y))=\pi F(y).$$

For $F(y)=yx$ one takes $\sigma$ to be the identity by centrality.
For the induced automorphisms $\bar\theta^{\pm1}$ on $Y$, take the restrictions
of $\theta^{\pm1}$ to $A$. This proves `proj_translated_proj`,
`proj_forward_proj` and `proj_symm_proj`.

Consequently $B_x(q)=\pi(s(q)x)$ has inverse $B_{x^{-1}}$, and
$I=\pi\bar\theta^{-1}s$ has inverse $\pi\bar\theta s$. The hypothesis
`Invariant` makes these maps and their inverses measurable, and makes
$B_x$ and $I$ measure preserving. For $t_a(q)=\bar\theta^{-1}(s(q)a)$,
the same descent identity gives $\pi t_a=I\circ B_a$. Thus $\pi t_a$ is
also a measurable equivalence preserving $\nu$ (`measurePreserving_twisted`).
The base measurability needed here already follows from `Invariant` and the
composition formulas, so the separate hypothesis `Measurable π` is redundant
for this proof.

## Unitarity

For any measurable complex phase $w$ of modulus one, `exists_phase_unitary`
sends $v\in L^2(Q,\nu)$ to the class of $q\mapsto w(q)v(q)$. The pointwise
norm gives both `MemLp` and equality of norms. Almost-everywhere evaluation
of addition and scalar multiplication gives linearity, and multiplying by
$w^{-1}$ supplies a preimage of each vector. For a measure-preserving
measurable equivalence $e$, `Lp.compMeasurePreservingₗᵢ` similarly gives a
linear isometry onto the whole space since pullback by $e^{-1}$ supplies
preimages. Composing these operations gives $v\mapsto w\cdot(v\circ e)$.

The section is measurable, and right translations and $\bar\theta^{-1}$
are continuous on the Borel space $Y$. Hence $q\mapsto s(q)x$ and $t_a$
are measurable. The phase $p$ is measurable as a complex function by
`MeasurableSection`, and $\bar\omega$ on $Y$ is continuous by
`continuous_quotientUnitaryWeight`. Thus `exists_realizes` applies the
construction twice to give, almost everywhere for each vector and parameter,

$$
\begin{aligned}
(R(x)v)(q)&=p(s(q)x)v(B_x(q)),\\
(T_d(a)v)(q)&=\bar\omega(t_a(q))p(t_a(q))v(\pi t_a(q)).
\end{aligned}
$$

The second formula uses the weight on $Y$ evaluated at $t_a(q)$, so
$\bar\omega$ itself need not descend through $\pi$.

## Representatives and action laws

Take any families satisfying these formulas. If $\phi$ represents $v$,
[reconstruction](CentralPullbackCoordinates.md) gives
$\bar\phi(y)=p(y)f(\pi y)$ everywhere with $f=\bar\phi\circ s=v$ almost
everywhere. For $g\mapsto\phi(gx)$, the transformation by $\chi$ follows
from associativity. Substitute $y=s(q)x$ into reconstruction and pull the
equality $f=v$ back along $B_x$. This gives `Realizes.right`.

For the twist, put $u=\theta^{-1}(d^{-1}ga)$. The function
$g\mapsto\omega(u)\phi(u)$ transforms by $\chi$ by the central transport
part of [`pointwise`](RationalPullbackProof.md) and
$\chi(\theta z)=\chi(z)\omega(z)$. The factor $\theta^{-1}(d^{-1})$
lies in $\Gamma$, so `action_apply` removes it from both factors.
On the section the value is therefore $\bar\omega(t_a(q))\bar\phi(t_a(q))$.
Reconstruction and pullback of $f=v$ along $\pi t_a$ prove `Realizes.twist`.
Both pullbacks preserve almost-everywhere equality by measure preservation.

By `coordinates` every vector has a representative. Equal functions represent
equal vectors, and scalar multiplication respects representation. The identity
and product laws of `rightAction` therefore give $R(1)=1$ and
$R(xy)=R(x)R(y)$. For $z\in A$, the equality
$\phi(gz)=\phi(zg)=\chi(z)\phi(g)$ gives $R(z)=\chi(z)1$. The common
almost-everywhere formula for $T_d(a)$ gives $T_d(a)=T_e(a)$ by extensionality.
Finally `pointwise` applied to a representative gives

$$T_d(xa\theta(y))v=\omega(y)R(x)T_d(a)R(y)v.$$

Indeed the right side is represented by first translating by $y$, then
applying the twist at $a$, then translating by $x$ and scaling by $\omega(y)$.
Each invocation uses only the almost-everywhere equality for the particular
parameters and vector involved.
