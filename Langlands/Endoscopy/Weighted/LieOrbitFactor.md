# Transfer on a matching stable Lie orbit

Fix a matching stable class for a single endoscopic Lie parameter. In the
application $S$ is the group of geometric points of the simply connected
Levi, $V$ the geometric Lie algebra and $\Gamma$ the absolute Galois group.
Let $x$ be a rational base point, $A$ the geometric points of its torus
centralizer and $e$ the equivariant identification of the stabilizer with
$A$. `LieOrbitFactor` uses just the compatible actions, local constancy of
Galois orbits in $S$, the commutative coefficient group and identification,
a character $\chi$ of locally constant $H^1(\Gamma,A)$ and a base value
$B\in\mathbb C^\times$. There is no discriminant factor.

For a [transporter](../StableOrbit.md) $g$ from $x$ to a rational point,
`classOf` and `value` compute

$$
  c_g=[\sigma\mapsto e(g^{-1}\sigma(g))],\qquad
  \Delta(g\cdot x)=B\chi(c_g).
$$

In Kottwitz's (5.1) the element $h$ takes the new point to the base point.
Putting $h=g^{-1}$ gives $h\sigma(h)^{-1}=g^{-1}\sigma(g)$, so $\chi$
in that convention is the **inverse** of pairing with $s_{T_G}$.
`base` is an independent input. Taking it to be one for Kottwitz's
Kostant representative uses his Theorem 5.1. Identifying a hyperspecial
normalization with a particular base value requires a separate comparison.

`classOf_eq` uses `StableOrbit.parametrization` to prove independence of
the transporter even when its endpoint moves in the same rational class.
`atPoint` chooses a transporter to a rational point in the geometric orbit.
`factor` extends this unit-valued function by zero to $V$ and `factor_smul`
evaluates it using any transporter. In particular, in the refinement of an
orbit in Waldspurger §5.4, evaluate at the point $a^{-1}X_{\rm SC}a$ of
(5). The manuscript §3.11 uses this ordering on both sides. The prose
after (5) in the weighted article reverses it.

## The adjoint action

`adjointLifts Γ S` consists of $t$ with $t^{-1}\sigma(t)\in Z(S)$ for
all $\sigma$. These are the lifts relevant to rational adjoint conjugation.
Assume $Z(S)$ fixes $x$. Left multiplication by $t$ preserves the set of
transporters and centrality gives

$$
  (tg)^{-1}\sigma(tg)=t^{-1}\sigma(t)\,g^{-1}\sigma(g).
$$

`classOf_translate` proves $c_{tg}=c_t c_g$. Hence
`adjointCharacter` is the homomorphism $t\mapsto\chi(c_t)$, constant on
central fibres by `adjointCharacter_eq`. `factor_adjoint` gives
$\Delta(t\cdot y)=\chi(c_t)\Delta(y)$ for every $y\in V$. Outside the
matching rational orbit, apply the inverse translation to check that the
translated point is outside too. This proves the transformation rule for a
supplied character. Detecting ramification on integral adjoint elements
and constructing the matching class are separate questions.

## Sources

* R. E. Kottwitz, *Transfer factors for Lie algebras*, §§5.2, 5.5–5.9,
  pp. 135–137, especially (5.1), `kottwitz-transfer-lie-1999-pdf`, SHA-256
  `061b0afa0463613f86b5320cf657f635c466126df2c2d88daa15408f16f862f7`.
* J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
  §5.4 (5)–(6), pp. 154–155, `waldspurger-2009-twisted-weighted-fl`, SHA-256
  `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`.
* J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue*, manuscript,
  §3.11 p. 42, `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
  `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`.
