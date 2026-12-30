# Coordinates of the refined point and the central correction

In the proof of Proposition 4.4.1 of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), a local refined element is transported from an endoscopic torus and compared with the central factor on the simply connected cover. This module computes the two terms in global geometric coordinates.

A commuting square of quotient maps of tori remains commutative after completion by functoriality of base change. `torusPlacePull` is the resulting pullback of local plus points. Its geometric character is obtained by precomposing with the original map on quotient cocharacters, by naturality of `completionLattice`.

For `RefinedFamily.restricted_coordinates`, restricting the refinement to the completed endoscopic torus gives the coordinates of `barPoint` by the restriction comparison and the defining property of the refinement. Given a square from the group torus pair to this endoscopic pair, `onTorus` pulls this point back. Thus `onTorus_coordinates` evaluates `barPoint` on the image of the given cocharacter. This calculation uses only commutativity of the square.

For the correction, let $x$ be a cocharacter of the adjoint torus from the covering pair and $z$ one of the adjoint torus used to define the local adjustment. Suppose their images in the algebraic fundamental group of the adjoint group agree. `CoverDiagram.scRestriction_factor_coordinates` evaluates the restricted central point at $x$ as the simply connected part of the adjustment evaluated at $z$. The proof uses restriction compatibility, substitutes the equality of images, and writes projection using the inverse change of presentation in `scFactorAt_apply`.
