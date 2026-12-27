# Comparison and descent on the auxiliary group

`ZPairGroupStatement` combines `ZPairCharacterStatement` and
`GroupFibreStatement` as premises. It concerns the comparison in Kaletha,
arXiv:2209.14357v2, (4.3.3), Proposition 4.5.1 and Remark 4.5.2
(pp. 63, 65–68), with a compatible classical splitting fixed.

For a z-extension of $H$, `zProjection` maps $H_1(F)$ to the rational
points of $H$ in the coordinates of the local group cover. It composes
the map on sections with the comparison to affine points. The result
supplies the exact sequence on points with this projection and the given
central inclusion. For the chosen dual realization, z-pair $ξ$ and
splitting $s$, it gives an ordinary cocycle $z$ with
$ξ(s(w))=d.\mathrm{new}(z(w)^{-1})d.s(w)$ in character coordinates.
The character $ν$ of $H_1(F)$ paired with this cocycle restricts to
$λ_1^{-1}$ for $λ_1$ given by `ξ.lambdaH Q .prime`.

Take a label $t$ killed by two and a parameter cochain $u$. Assume a
genuine character $ψ$ of the group cover with `HasGroupParameter` along
the specified family of torus lifts. `LocalCharacterStatement` describes
one source of this input. The comparing character on the fibre product is
$ψ_1(c,a)=ψ(c)ν(a)$. It is genuine in the covering kernel and restricts
to $λ_1^{-1}$ in the auxiliary kernel. A single linear isomorphism $T$
sends each anti-genuine function $f$ on the cover to a function satisfying
$$
(Tf)(a)=f(c)ψ_1(c,a)
$$
for every pair of lifts of the same element. In particular the right side
is independent of $c$ and transforms by $λ_1^{-1}$ under the central torus.

`ComparesOnGroup` applies this isomorphism at every maximal torus and every
position satisfying `ComparesAtPosition` for the pulled-back cochain. The
root label is killed by two. The parameter determines a unique genuine root
character, the position determines a unique relative character, and the
identification with the algebraic root cover respecting characters is
unique. On the fibre of $s_0$ in the torus, `groupPrimeAt` computes $d_x$
by multiplying the inverse pinning value by the relative character and an
arbitrary scalar $ε$. It is anti-genuine, with $d_x(c)ψ(c)=εΔ$ there.
Its image under $T$ is $εΔν(a)$ above that same point and zero elsewhere.
Here $Δ$ is the scalar from the comparison at the torus position. The
identification of that scalar for a classical choice is a separate input.
No continuity of $ν$ or regularity of these fibrewise functions is asserted.
