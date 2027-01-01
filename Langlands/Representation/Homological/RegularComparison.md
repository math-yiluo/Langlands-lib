# Smooth and unrestricted regular RHom

Let $C$ be the complex smooth category for a locally compact Hausdorff
totally disconnected group $G$. Write $U$ for its inclusion into the
category of algebraic representations, $H=C_c^\infty(G,\mathbb C)$,
$A(X)=\operatorname{Hom}_G(X,H)$ with the right translations as in
[RegularExt](RegularExt.md), and $D(X)=A(X)^{\rm sm}$. All projective
resolutions below are in $C$. In particular, unrestricted Hom means
**all** left intertwiners on these same resolutions. The right action is
retained when passing to algebraic representations.

## The comparison map

`regularHomInclusion` is $UD\to A$, obtained by taking the counit of
the smooth part adjunction. `regularRHomRep` is the contravariant functor
represented by the complex $A(P_\bullet)$ on a projective resolution of
its input. It lands in the homotopy category of nonnegative cochain
complexes of algebraic representations. `regularRHomForgetIso` is the
composition isomorphism for applying $U$ after $D$ on complexes. Composing
it with the derived inclusion gives `regularRHomComparison`, a natural map

$$
 K(U)\,\mathbf R D \longrightarrow \mathbf R A.
$$

Here $K(U)$ is the functor induced by $U$ on the homotopy categories.
Both derived functors use injective resolutions in $C^{\rm op}$.

## Finite generation and independence of choices

For $X$ finitely generated over $\mathbb C[G]$ and any $t\in A(X)$,
choose a compact open subgroup giving common bi-invariance for the images
under $t$ of a finite generating set. Right translating $t$ by this
subgroup leaves the values on those generators unchanged. Since the
translates are still left intertwiners, equality on generators extends by
$\mathbb C[G]$-linearity. This proves `isSmooth_regularHomAction` and makes
the inclusion an isomorphism on $X$.

`isIso_regularRHomComparison_of_resolution` uses this argument in every
degree of a resolution by finitely generated projectives. The inclusion
is an isomorphism of complexes. The comparison formula
`InjectiveResolution.rightDerivedToHomotopyCategory_app_eq` conjugates
its image in the homotopy category by the canonical comparison
isomorphisms. Thus a single such resolution suffices, even without an
upper degree bound.

For an object admitting a [finite projective model](RegularResolution.md),
`regularRHomModelIso` identifies the left side with $A(P_\bullet)$ on
**any** ambient projective resolution $P_\bullet$. For $f:X\to Y$ and any
lift $P_X\to P_Y$ respecting the augmentation,
`regularRHomModelIso_naturality` identifies the map on the left with
precomposition by the lift. The proof combines naturality of the derived
inclusion with naturality of the canonical resolution isomorphism. Taking
$f$ to be the identity compares choices of resolution. No finite generation
of the chosen $P_\bullet$ is needed at this last step.

The construction formalizes the regular Hom calculation in Bernstein,
*Representations of p-adic Groups*, notes by Rumelhart, IV §5.1,
pp. 99–100, and explains how the regular bimodule in Bernstein,
Bezrukavnikov and Kazhdan, *Deligne–Lusztig duality and wonderful compactification*,
Theorem 1.1, p. 2, is retained. This comparison concerns the Hom side
before any cohomological shift.
