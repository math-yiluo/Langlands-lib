# Corresponding semisimple stable classes over a finite set of places

`Langlands.Stabilization.Descent.StableCorrespondence.endoscopicUnion`
defines $\mathcal O_{\widetilde G'}$ in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.5.1,
pp. 692–693, in coordinates at rational origins. For the local diagram
see vol. 1, I.1.8, pp. 11–12, and I.1.10, pp. 13–14.

## Over one field

A `Space` consists of a connected reductive group over a field $k$ and
the automorphism $\theta$ at the chosen rational origin. A point with
coordinate $p$ denotes $p\delta$ for this origin $\delta$. `Space.Point`
uses the semisimplicity condition `TwistedSemisimple`, preservation of a
geometric Borel pair. In characteristic zero `Space.orbit` uses
`TwistedElliptic.StablyConjugate`. Its transporter $x$ satisfies

$$
q=x^{-1}p\,\theta(x),\qquad
x\sigma(x)^{-1}\in I_p(\bar k)\quad(\sigma\in\Gamma_k).
$$

Here the stable centralizer is the image of the product of the fixed
centre and the neutral component of the twisted centralizer.
`Space.Class` is the range of this orbit map. Classes are sets of
semisimple rational points.

## Correspondence in pinning coordinates

For the original space $A$ and the endoscopic space $B$, `Data A B`
takes the geometric `NormChart` of `Endoscopy.SimultaneousTransfer` and
its Weyl compatibility. The chart supplies pinnings, the two origins
$e,e'$, and the torus quotient $\xi:T\to T'$ over $\bar k$. In an
application these must be the pinnings, corresponding origins and
quotient for the specified datum. Their construction from dual data is
external to the definition.

In `Correspond`, a common torus parameter $t$ and transporters $g,h$
give the two points after scalar extension as

$$
g^{-1}(t e)\theta(g),\qquad
h^{-1}(\xi(t)e')\beta(h),
$$

where $\beta$ is the twist on $B$. Thus the geometric pairs used here
are the pinned Borel pairs conjugated by $g^{-1}$ and $h^{-1}$.
The geometric norm relation alone would omit conditions (4) and (5)
of I.1.10. `Descends` requires Galois stability of the graph

$$
\{(g^{-1}s g,\ h^{-1}\xi(s) h) : s\in T(\bar k)\}.
$$

The action is the original rational Galois action on the two ambient
groups. Both projections cover their transported tori since $\xi$ is
surjective on geometric points. Invariance of the graph therefore
encodes invariance of both tori and equivariance of the transported
homomorphism. This is the geometric point description of descent for
tori in characteristic zero.

`fibre D O` contains an endoscopic stable class precisely when some
member of it corresponds to some member of $O$. This existential
formulation does not need a chosen representative.

## Product of completions

`atCompletion` base changes the group and twist to
`Geometric.AtPlace F v`. `Classes A V` and `Points A V` are products
indexed by the places in $V$. `Charts A B V` supplies the local
correspondence data. For $O=(O_v)$ the class index set
`endoscopicClasses D O` is the product of the local fibres.
`endoscopicUnion D O` takes the union of the corresponding products of
local point sets. An empty local fibre gives an empty union.

The construction applies to individual twisted spaces. It does not
construct the real disjoint union of components of a $K$-space.
The index set is defined without assuming finiteness or choosing an
enumeration. Its finiteness requires a separate argument.
