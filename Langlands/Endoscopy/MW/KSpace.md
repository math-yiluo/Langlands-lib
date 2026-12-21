# Real twisted K-spaces in rational charts

The source is C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016), I.1.1 p. 3, I.1.3 p. 5 and I.1.11 pp. 15–17, especially (1)–(5) on p. 16 and the rational point argument on p. 17 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`). `RealKSpaceStatement` combines the coordinate consequences of this definition with a comparison to the [ordinary frame and K-condition](../../Stabilization/Geometric/Frame.md).

## Components and isomorphisms

`KSpace` uses a finite nonempty `MultipleGroup` over ℝ and a representative `frame` of its frame class. Every component has a connected reductive real group scheme, its derived group and the simply connected cover. The field `θ i` gives an automorphism over ℝ. We use the chart with origin $\gamma_i$ in which $x$ means $x\gamma_i$. Thus $g\cdot x\cdot h=g x\theta_i(h)$ on all test points. Taking $x=1$ realizes (4). This is the [rational chart model](../SimultaneousTransfer/AlgebraicOrbit.md) of the bitorsor. The real point set retains the component tag, as do the [semisimple and strongly regular loci](../SimultaneousTransfer/Source.md). `Conjugate` compares two real points by geometric conjugation after transporting the second to the first component.

Write $U=\operatorname{Spec}\overline{\mathbb R}$, using the algebraic closure as the complex field over ℝ. For $a:T\to U$, the frame supplies the group isomorphisms $\phi_{ij,a}$ on all test schemes. `SpaceMaps` specifies the image $t_{ij}$ of the origin of $j$. Left equivariance forces the formula
\[
 \widetilde\phi_{ij,a}(x)=\phi_{ij,a}(x)\,a^*t_{ij}.
\]
`transport` implements this as a bijection. `intertwine` is right equivariance at the origin on all tests. The frame already imposes (1)–(3) for the group maps and cochains. `KSpace.cocycle` adds the crossed homomorphism law on the simply connected groups. For $h=\pi_i\nabla_{ij}(\sigma)$ the extra equations `descent` and `compose` are
\[
 t_{ij}\theta_i(h)=h\sigma(t_{ij}),\qquad
 t_{ik}=\phi_{ij}(t_{jk})t_{ij}.
\]
These are (1) and (2) for the spaces evaluated at their origins. `SpaceMaps.Compatible` gives naturality, both actions and the two full equations on arbitrary tests. In (1) the translated map uses $a$ followed by the arrow of $\sigma$, keeping the argument $x$ unchanged.

## The image in first cohomology

For $c$ a locally constant simply connected cocycle put $p=\pi c$. `FixedImage` is the existence of one $g\in G(\overline{\mathbb R})$ with $\theta(p(\sigma))=g^{-1}p(\sigma)\sigma(g)$ for all $\sigma$. `Descends` writes the fixed point equation for $g\gamma$ in the twist by $p$. `FixedClasses` takes the quotient of the cocycles satisfying `FixedImage` by `Frame.SameImage`. The witnesses for reflexivity, symmetry and transitivity in `projectedSetoid` are the identity, the inverse and the product in reverse order. Equality is taken in $H^1(\mathbb R,G)$, allowing a witness without a lift to the simply connected cover.

`KSpace.enumerate` requires a unique representative index for every such cocycle at **each** base component. There is no separate assumption that every listed class is fixed. `KSpaceCoordinatesStatement` asserts the fixed point test, invariance under changing the rational origin, the full compatibility laws, and a bijection sending each index to the actual projected class of the frame cocycle. It also gives the converse to the enumeration condition. The fixed point calculation and origin change are formulated even for cochains, since they only use pointwise group operations.

`OrdinaryKSpaceStatement` asks that each `LocalKGroup ℝ` and each chosen frame in its class give a `KSpace` with that very multiple group and frame, with identity twists and unit shifts. Conversely, such a `KSpace` must satisfy Arthur's K-condition for every frame in the class. This comparison is derived by specializing (5) to the identity action and using the inner change formula in `Frame.Equivalent`.

The module states these results. It treats the K-space before adding the finite outer order and Weil class of a triplet. Existence from a single real twisted component, stable conjugacy and the common endoscopic data are separate assertions.
