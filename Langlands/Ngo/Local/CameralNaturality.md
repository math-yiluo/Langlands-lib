# Changing a cameral point and acting by Frobenius

`Langlands.Ngo.Local.CameralNaturalityStatement` gives two naturality
properties of the tame quotient in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.9, pp. 49–53. The first concerns the chosen cameral
point of §3.7.3. The second gives the compatibility with the action on
cocharacters used in §8.2.4, pp. 143–144. This is a derived formulation on
the generic fixed Weil group.

## Input and class maps

Write $R=K[[t]]$, $F=K((t))$ and $W$ for the Weyl group. The residue
field is algebraically closed. A finite $R$-algebra $C$ with $W$-action
injects into its generic fibre, of dimension $|W|$ over $F$. A branch
$y:F\otimes_R C\to L$ over a finite Galois extension has free $W$-orbit.
Its inertia action is given by $\theta:I\twoheadrightarrow\mathrm{Gal}(L/F)$
and $\pi:I\to W$. A tame coordinate, primitive root and lift of its
rotation exist. On the normalization the branch is given by $r$ with
residue map $s$, invariant after composition with $r$ under $\pi(I)$.
These are the splitting and branch hypotheses used for `CameralQuotientStatement`.

`IsCameralPair` selects exactly the two coordinate conditions on the
maps in `CameralCentreFormula`. They specify the quotient $f$ on generic
points with values in $Y_I$, and the identification $j$ of components
of the fixed torus with the torsion in $Y_I$. The statement asserts that
such a pair exists. Both conditions hold in **every** tame coordinate.

## Weyl translation

`CameralRelabelling` uses the same field $L$ and the point $y'=y\circ w$
for $w\in W$. Its monodromy is $\pi'(i)=w^{-1}\pi(i)w$, the convention
for a right translate in `WeylTransportStatement`. On $C$ the integral
branch is precomposed with $w$ as well. The full `CameralCentreFormula`
holds there, including surjectivity and the kernel description using
central sections. For any two pairs at the two branches the new class
of the same generic point is the old class carried by the additive
equivalence induced by `w.val.coweightMap`. This is the transpose of
`w.val.weightMap` on characters. Pullback along the latter compares $j$
and $j'$. Components of the centre have the identity comparison since
$W$ acts trivially on $X/Q$.

## Arithmetic action

`CameralFrobenius` identifies $I$ with a normal subgroup $J$ of a group
$\Gamma$ acting on $Y$ by $\tau$ and restricting to the given inertia
action. For a lift $\phi\in\Gamma$ it takes as input compatible maps on
constants and splitting field, and a pullback $b$ on characters adjoint
to $\tau(\phi)$ preserving $Q$. Every target inertia element must have
a compatible source element on the field and on characters. The action
$S$ on generic points is supplied with its formula **before** taking
classes, namely the branch evaluation of $S(p)$ is the evaluation of $p$
precomposed with $b$ and mapped on values by the field map.

The conclusion identifies the two coinvariant groups by matching
representatives. Under this identification $f(S(p))$ is the image of
$f(p)$ under `inertiaCoinvariantAction J φ τ`. The same equivariance
holds for $j$ and for `centreToCoinvariants`, with the indicated
pullbacks on character groups and action on constants. The formula on
representatives and independence of the lift modulo $J$ are those in
`CameralTransportStatement`. The result applies to a geometric Frobenius
lift with the specified branch data. It does not construct a descent
datum or a Frobenius lift.
