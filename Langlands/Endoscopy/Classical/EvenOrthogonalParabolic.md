# Standard flags and Levi actions in even dimension

`Langlands.Endoscopy.EvenOrthogonal` uses the rational coordinates of
[EvenOrthogonal](EvenOrthogonal.md) for $G=\mathrm O_{2n}$,
$G^\circ=\mathrm{SO}_{2n}$, $n=m+1$ and $d\in F^\times$. The intended field
has characteristic zero. All subgroups here are groups of field points.
The superscript $\circ$ refers to the algebraic component, without a
connectedness assertion about a topology on those points.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§§1.1–1.2, pp. 16–17 and §A.3, pp. 140–141. The rule for extending the
subgroups is from §1.2. The flag and block formulas below are a coordinate
realization derived from the antidiagonal pairing and middle swap of §A.3.
They require no local-field structure or root-vector choices.

## Flags and their opposites

Use $u_i,v_i$ for the left and right hyperbolic basis vectors with
$0\le i<m$. Write $U_k=\langle u_i:i<k\rangle$ and
$V_k=\langle v_i:i<k\rangle$. `Cuts m` records any finite subset of
$\{1,\ldots,m\}$. `StandardFlag.spaces` selects the $U_k$ at those cuts
and optionally appends $U_m+F(r,1)$ for a specified $r^2=d$ in the middle
plane. Thus both wings occur for split $d$ and neither for nonsplit $d$.
`eraseWing` omits that step and `flip` negates the chosen root.
`oppositeSpaces` selects the corresponding $V_k$ and appends
$V_m+F(-r,1)$ precisely when the original flag has that last step.

`connectedP` intersects the stabilizers of the selected spaces with SO,
using `siegelParabolic` for its subspace stabilizer formula even at steps
below maximal dimension. `connectedM` imposes preservation of the opposite
spaces too. Preserving the two flags forces block diagonality, since each
successive block is recovered by intersecting a flag space with the
perpendicular of the preceding opposite space. The empty flag gives SO
for both groups. A wing with the $m$-step already selected adds redundant
conditions in SO, since the action on $U_m^\perp/U_m$ has determinant one
and fixes both split lines. This includes $m=0$ with the zero step implicit.

## The extension in the full group

`standardBorel` embeds `borel` into $G$. `standardTorus` imposes the complete
opposite common flag as well. In the splitting coordinates of §A.3 the
Borel is upper triangular and this torus is diagonal. In rational coordinates
the torus allows the full SO of the binary plane. `pairNormalizer` is the
intersection of their normalizers in $G$, the source's $T$.
`StandardFlag.Stable` requires $T$ to normalize $P^\circ$. In this case
`parabolic` and `levi` adjoin $T$ to $P^\circ$ and $M^\circ$ respectively
by subgroup join. The product descriptions require normalization, including
normalization of this particular Levi. In the other case they retain
$P^\circ$ and $M^\circ$ unchanged. This rule depends on the stabilizer,
which can be preserved even when the chosen flag moves.

## Block formulas

`Cuts.last` is the largest cut $l$, with default zero. At endpoint $b$ let
$s$ be `start`, the largest earlier cut or zero. `Blocks F` is the product
of $\mathrm{GL}_{b-s}(F)$ over all endpoints, with zero-based coordinates
$[s,b)$. On a paired frame $u_i,v_i$, `pairedAction` sums over these intervals.
Writing $B$ for `pairing`, its contribution from a block $A$ is

$$\sum_{i,j=0}^{b-s-1}\left(A_{ij} B(x,v_{s+j})u_{s+i}
 +(A^{-1})_{ji} B(x,u_{s+j})v_{s+i}\right).$$

The two actions preserve the duality pairing. In §A.3 order the right
coordinates occur in reverse order, so the corresponding matrix there is
$J_{b-s} A^{-t} J_{b-s}$. `blockAction` uses the original pairs up to $l$.
Only indices below $m$ occur in those sums, so the dummy root argument
zero has no effect. `shift` identifies the remaining $m-l$ pairs and the
binary plane with the smaller rational model. `blockAction` adds the
prescribed isometry on those coordinates. Restricting that isometry to SO
specifies the connected formula.

For `wingAction`, `finish` appends the endpoint $m+1$. At index $m$,
`leftAxis` and `rightAxis` use $(1/2,1/(2r))$ and $(1/2,-1/(2r))$.
They pair to one and go to the first and second middle axes under
$(x,y)\mapsto(x+ry,x-ry)$. Replacing $r$ by $-r$ interchanges them.
This action covers every coordinate using GL blocks alone. When $l=m$ the
last block is GL₁, giving the split connected binary factor. The full
extension in this case uses `blockAction` with O₂, retaining the reflection.
These are vector formulas. Bundling them as multiplicative equivalences
onto the specified subgroups is a separate mathematical assertion.
