# Central inversion in a product

This example in `Langlands.Endoscopy.RationalPullback.Central.Product`
specializes the [section model](CentralPullback.md) and the
[unitary action statement](CentralPullbackStatement.md). It checks the
character convention in the automorphic term of C. Mœglin and
J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, printed pp. 1203–1204 (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The product is an abstract example derived from the formula. Its compact
circle plays the role of a central subgroup, without identifying it with
an adelic split component or imposing MW's normalization on the fixed subgroup.

## The data

Take any topological group $H$ and subgroup $\Lambda$. In $G=S^1\times H$
take $\Gamma=1\times\Lambda$ (`rational`) and $A=S^1\times 1$ (`axis`).
The definition `datum` uses

$$\theta(z,h)=(z^{-1},h),\qquad \omega(z,h)=z^{-2},\qquad \chi(z,1)=z.$$

The intersection is trivial and $\chi(\theta(z,1))=z^{-1}=z\omega(z,1)$.
The value at $(-1,1)$ distinguishes $\chi$ from the trivial character.
`base` sends $\Gamma(z,h)$ to $\Lambda h$ and `first` sends it to $z$.
The section `chart` uses `slice` sending $\Lambda h$ to $\Gamma(1,h)$,
with coordinate `centralPoint` applied to `first`. Hence the reconstruction
of $f$ at $\Gamma(z,h)$ is $zf(\Lambda h)$.

Equip both quotients with their Borel structures. The only measure needed
is $\nu$ on $\Lambda\backslash H$ with all right translations measure
preserving. `model Λ ν hν` keeps this measure. Its fields check continuity
of the weight and measurability of the projection, section and phase using
continuity on the groups and the quotient maps. On the base the twist in
either direction is the identity and translation by $(z,h)$ is translation
by $h$, giving `Invariant` from `hν`.

For these parameters in universe `u`, the following Lean term specializes
the existence clause of `ActionStatement`.

```lean
fun (h : ActionStatement.{u}) =>
  let M := model Λ ν hν
  (h (datum Λ) (chart Λ) ν M.weight M.projection M.measurable M.invariant).1
```

Its conclusion is `∃ R T, Realizes (datum Λ) (chart Λ) ν R T`.
The coordinate statement specializes by `h (datum Λ) (chart Λ)` for
`h : CoordinatesStatement.{u}`.

## The resulting multiplier

At $q=\Lambda k$ the twisted argument for $a=(z,h)$ in the rational
quotient is $\Gamma(z^{-1},kh)$. Thus the two factors in the multiplier
are $z^2$ from $\omega$ and $z^{-1}$ from $\chi$. Their product is $z$,
the same as the phase for ordinary translation. `ProductStatement` asserts
nontriviality of $\chi$, this multiplier and base map pointwise, and the
existence of a realization with

$$T_d(z,h)v=R(z,h)v,\qquad
  (T_d(z,h)v)(q)=zv(qh)\quad(\nu\text{-a.e.})$$

for every $d\in\Gamma$, $z,h$ and $v$. This module supplies the input data
and states the resulting proposition without proving it.
