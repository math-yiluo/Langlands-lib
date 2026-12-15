# Two rational pullbacks on adelic general linear groups

This is a specialization of the [rational pullback](RationalPullback.md) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, printed pp. 1203–1204 (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The choices of matrix group and automorphisms are examples of the formula.

For every number field $F$ and $n\in\mathbb N$ use `Global.AdelicGL F n`,
the matrix unit group over the full adele ring, and the diagonal map
$\iota=$ `Global.AdelicGL.rational F n` from `Global.RationalGL F n`.
`glRational F n` is $\Gamma=\operatorname{im}\iota$. The linear equivalence
`glFunctions F n` identifies `Automorphic.RationalInvariantFunctions F n`
with `Functions (glRational F n)`. In one direction each element of the
image has a rational preimage and in the other each rational matrix has
image in the subgroup. Both maps preserve the underlying function exactly,
so `Automorphic.rationalRightAction` agrees with `rightAction` under this
identification.

## Inverse transpose

`glTwist F n` uses `GeneralLinear.inverseTransposeContinuous` on the adele
ring, so $\theta(g)=(g^{-1})^{\mathsf T}=\theta^{-1}(g)$.
`glTwist_mem` uses `Automorphic.inverseTranspose_rational` and involutivity
to check preservation of $\Gamma$ in both directions. For $n>0$ the scalar
$2I_n$ goes to $\frac12 I_n$, so this twist is nontrivial. In rank zero the
group is trivial.

For $d\in\mathrm{GL}_n(F)$, $a,g\in\mathrm{GL}_n(\mathbb A_F)$ and a
unitary character $\omega$ trivial on $\Gamma$, `glAction F n ω hω d a`
sends $\phi$ to

$$ g\longmapsto\omega(t)\phi(t),\qquad
   t=\big((\iota(d)^{-1}ga)^{-1}\big)^{\mathsf T}. $$

For instance `glAction ℚ 2 1 (fun _ _ => rfl) 1` takes $a$ to the unweighted
operator with $t=((ga)^{-1})^{\mathsf T}$ on adelic $\mathrm{GL}_2$.
For the [comparison statement](RationalPullbackStatement.md), take
`Γ := glRational F n`, `θ := glTwist F n`, `hθ := glTwist_mem F n`,
`d := ⟨_, d, rfl⟩` in the image and `φ := glFunctions F n φ`.
The weighted clause uses continuity of $\omega$, a Borel quotient measure
preserved by all right translations and inverse transpose on the quotient,
and an $L^2$ representative equality there. The resulting order is
$R(a) I_\theta M_\omega$. This example supplies no measure assumptions
automatically.

## Identity

`glOrdinary F n d a` uses the identity automorphism and the trivial character.
The argument is $\iota(d)^{-1}ga$, so the ordinary clause of
`PointwiseStatement` specializes to `rationalRightAction F n a` on the same
carrier. `glOrdinary ℚ 2 1` gives the corresponding ordinary family over
$\mathbb Q$.
