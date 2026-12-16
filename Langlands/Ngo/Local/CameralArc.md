# Geometric cameral arcs and their tame conductors

Ngô, *Le lemme fondamental pour les algèbres de Lie*, printed p. 47,
(3.7.3)–(3.7.4), defines the discriminant degree, the homomorphism from
geometric inertia and its defect. The comparison with a primitive
rotation uses §5.7, printed p. 102.

## Coordinates and actions

Let $K$ be algebraically closed and $P$ a reduced root datum with character
lattice $X$ and Weyl group $W$. On the geometric disc write $R=K[[t]]$,
$F=K((t))$ and $\Omega=F^{\mathrm{sep}}$. The scoped algebra structures on
$\Omega$ use the natural inclusions of the constants and of the disc ring
through $F$. The group $I=\operatorname{Gal}(\Omega/F)$ fixes the constants.

An arc $a$ gives a $K$-algebra map from the invariant ring of the toral
algebra $S=\operatorname{Sym}_K(K\otimes_{\mathbb Z}X)$ to $R$. We work
where the product of all roots has nonzero image. Its order in $R$ is
`discriminantOrder a`. This is the degree of the pullback divisor since
$R$ is a discrete valuation ring with residue field $K$. The implementation
converts the power series order to a natural number and only uses the
result on this nonvanishing locus.

`IsCameralLift a x` requires that a $K$-algebra map $x:S\to\Omega$ agree on
the invariant ring with $a$ followed by $R\to F\to\Omega$. Given freeness
and existence of the orbit translates, `cameralMonodromy P x h` is the
homomorphism $\pi:I\to W$ determined by
$$
\sigma(x(f))=x(\operatorname{toralAction}(\pi(\sigma))f).
$$
The action on functions is a left action, hence the geometric point here
has a right action. Equivalently, for the left action on points,
$\pi(\sigma)\sigma(x)=x$.

`characterAction` is the Weyl action on $X$. A tangent vector to the split
torus at the identity gives an additive function on characters by writing
their values as $1+\epsilon v(x)$ over the dual numbers. This identifies
the split toral Lie algebra with `toralLie K X`, the $K$-linear dual of
$K\otimes_{\mathbb Z}X$. Accordingly `lieAction` uses the inverse Weyl
element on characters before evaluating the functional. The formula on
pure tensors is `lieAction_apply`. The integer `cameralConductor P x h` is
the dimension of this Lie algebra minus the dimension of its subspace fixed
by the entire image of $\pi$.

## Monodromy statement

`CameralMonodromyStatement` assumes the finite root system and finite free
lattices, a base of the reduced root datum, `GoodCharacteristic K b`, and
the nonvanishing condition above. It asserts that lifts exist and form a
free transitive $W$-orbit. Each lift satisfies the orbit condition, the
monodromy has open kernel and factors uniquely through `TameInertia K`, and
the conductor is independent of the lift. For every primitive $|W|$-th root
of unity $\zeta$ in $K$, there exists an inertia element acting by $\zeta$
on the $|W|$-th roots of $t$. Every such element maps to a generator of the
image and computes the conductor by its single fixed space.

The regular toral quotient supplies the geometric orbit. Invertibility of
the Weyl order gives tame factorization, and the primitive rotation at level
$|W|$ restricts to a primitive rotation at the order of the image. These are
the reasons for including the generator comparison in the formulation.
