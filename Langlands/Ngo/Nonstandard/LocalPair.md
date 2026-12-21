# Local input for the nonstandard fundamental lemma

`LocalPair` spells out the disc, groups, sections and stabilizers in Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §§1.12.1–7, pp. 23–25. Its purpose is to tie the integral models and the actual rational Lie elements in [the orbital integral](LiePicard.md) to the same paired root data and the same point of the characteristic base.

## Disc and paired characteristic bases

The finite field is $k$. The local field $F$ has valuation ring $R$ isomorphic as a $k$-algebra to $k[[t]]$. The variable $t$ need not be fixed. The rational isogeny $\psi$ uses pullback from the second character space to the first. `GoodResidueCharacteristic` includes both lattice index conditions of §1.12.5 and both strict bounds $\operatorname{char}k>2h_i$ of §1.12.7. The outer actions of a common group on the two based data satisfy `ActsTogether` element by element. Their common étale torsor is over $\operatorname{Spec} R$.

The [comparison](ToralDescent.md) of Cartan spaces $g$ and that of characteristic bases $h$ have to be induced by $\psi$ in torsor frames. An integral section on the first side gives the second by composition with $h$. Its generic point $c$ lies in the regular semisimple open, and the second generic point is $h(c)$. The [cameral tori](../CameralTorus.md) are taken at these very points. Regularity is only required on the generic fiber. The integral section may meet the discriminant on the special fiber.

## Pinned integral group and rational Lie element

A `ReductiveLieOrbit` on each side supplies a connected reductive group over $F$, its integral model, the models of both Lie functors and a rational element with a specified isomorphism from the corresponding cameral torus to its scheme stabilizer. The presentation includes the separable closure with its compatible topology and the finiteness witness for the sum over rational classes used by `stableLieIntegral`.

`PinnedOrbit` requires a split pinned group over $k$ with the given based datum. The descent action on the pinning must give the prescribed action on characters. An isomorphism identifies the pinned twist over the disc with the integral model of the orbit. The Lie isomorphism is required to induce that very isomorphism on infinitesimal kernel points. In each torsor frame the characteristic map is the scalar extension of the split map given by Chevalley restriction, transported across the root datum identification.

`ReductiveLieOrbit.modelPoint` takes the rational Lie element back along the generic Lie isomorphism of the integral model, then projects to its integral Lie scheme. The pullback square gives a morphism over the disc. Its characteristic image must be the specified generic parameter. Thus the rational Lie element can be any representative with this image. The orbital integral tests integrality along the orbit.
