# Flag stabilizers and Levi products for p-adic quasi-split SO(2m+2)

Let $F$ be a p-adic field (`PadicField p`), $m\ge0$ and $d\in F^\times$. The
Library has two models of the quasi-split group $\mathrm{SO}_{2m+2}$ of
discriminant $d$.

- The rational model of `Langlands.Endoscopy.Classical.EvenOrthogonal`: the
  space `EvenOrthogonal.Space m F` of functions on
  `Index m = Half m ⊕ Half m`, with `Half m = Option (Fin m)`, carries the
  symmetric form `EvenOrthogonal.form m d` of $H^m\perp\langle2,-2d\rangle$.
  The hyperbolic pairs are the basis vectors of `.inl (some i)` and
  `.inr (some i)`, and the binary plane is spanned by those of `.inl none` and
  `.inr none`. Its special orthogonal group is `special m d`, and
  `EvenOrthogonal.matrix g` is the matrix of $g$ in the standard basis. For a
  standard flag `s : StandardFlag m d` (a set of cuts `s.cuts` and an optional
  wing $r$ with $r^2=d$), `s.connectedP` is the subgroup of `special m d`
  stabilizing the spaces `s.spaces` of the flag (the common flag spaces
  `flag m F k` for $k$ in the cuts, and the completion `completion m r` for a
  wing $r$), and `s.connectedM` is the subgroup of `s.connectedP` that also
  stabilizes the opposite spaces `s.oppositeSpaces`.
- The matrix model of `Langlands.Endoscopy.Classical.EvenOrthogonalMatrixModel`:
  the subgroup `MatrixModel.points m d` of $\mathrm{GL}_{2m+2}(F)$ on the
  coordinates `Coord m` $=\{0,\dots,2m+1\}$, defined by the Gram matrix
  `gramUnit m d` and the determinant. The standard parabolic
  `standardParabolic F s` of
  `Langlands.Endoscopy.Classical.EvenOrthogonalJacquetCell` has as $P$ and $M$
  the block upper triangular and block diagonal subgroups of the label shape of
  `cells s`, conjugated by the basis change `basis s` (the identity without a
  wing, the wing basis of $r$ otherwise) and cut out of `points m d`.

This module states that the two models agree, that $P$ and $M$ are the flag
stabilizers of the rational model, and that $M$ is the Levi product of
AGIKMS. The statements quantify over the prime $p$, the p-adic field $F$, the
rank parameter $m$, the discriminant $d$ and the flag. The module states them
and does not prove them.

## The coordinates

`coord m i` is the coordinate `EvenOrthogonal.position m i` of `Index m`, as
an element of `Coord m`: the vector `.inl (some i)` goes to $i$, the vector
`.inr (some i)` to $2m+1-i$, and the two binary vectors `.inl none` and
`.inr none` to $m$ and $m+1$. This is the order of AGIKMS Appendix A.3.

## The statements

- `ComparisonStatement`: there is a group isomorphism
  $e:$ `special m d` $\xrightarrow{\sim}$ `points m d` such that $e(g)$ has the
  entry `matrix g i j` at `(coord m i, coord m j)`. So the matrix model is the
  special orthogonal group of the rational model written in the coordinates
  `coord m`. Moreover, for every flag $s$, $P$ is the image under $e$ of
  `s.connectedP` and $M$ is the image of `s.connectedM`. So $P$ is the
  stabilizer of the isotropic flag of $s$, and $M$ the stabilizer of that flag
  and of its opposite flag.
- `BlockLeviProductStatement`: for a flag $s$ with cuts $c$ that has no wing,
  or whose largest cut `c.last` is $m$, there is a group isomorphism
  $$e:\ \prod_{k\in c.\mathrm{ends}}\mathrm{GL}_{\mathrm{width}\,k}(F)\times
  \mathrm{SO}_{2(m-c.\mathrm{last})+2}(F)\ \xrightarrow{\ \sim\ }\ M,$$
  with the product written `c.Blocks F.Carrier × special (m - c.last) d`.
  In the coordinates `coord m`, $e(a,h)$ is the matrix of the linear map
  `c.blockAction a h` of `Langlands.Endoscopy.Classical.EvenOrthogonalParabolic`:
  its entry at `(coord m i, coord m j)` is the $i$-th coordinate of the image of
  the $j$-th standard basis vector. The block $a_k$ acts on the hyperbolic
  vectors `.inl (some i)` of the block of $k$ and its inverse transpose on their
  duals `.inr (some i)`, and $h$ acts on the remaining hyperbolic pairs and the
  binary plane, identified with the smaller rational model by `Cuts.shift`.
- `WingLeviProductStatement`: for cuts $c$ and a wing $r$ with $r^2=d$, there
  is a group isomorphism from `c.finish.Blocks F.Carrier`, the product of
  $\mathrm{GL}_{\mathrm{width}\,k}(F)$ over the cuts of $c$ with $m+1$
  appended, onto the Levi subgroup $M$ of the flag `⟨c, some r⟩`, which in the
  coordinates `coord m` is the matrix of `c.wingAction r a`. Each block acts on
  the vectors `leftAxis m r i` of its interval and its inverse transpose on the
  dual vectors `rightAxis m r i`. For $i<m$ these are the hyperbolic basis
  vectors; at $i=m$ they are two isotropic vectors spanning the binary plane,
  which therefore lies in the last block, of width $m+1-{}$`c.last`.
- `LeviHypothesesStatement` is the conjunction of the three statements, in this
  order, at the same universe level.

The two Levi statements are the Levi product descriptions of the connected
Levi subgroup `s.connectedM` in `BlockLeviStatement` and `WingLeviStatement` of
`Langlands.Endoscopy.Classical.EvenOrthogonalParabolicStatement`, transported
to the matrix model.

## Scope

The isomorphisms are isomorphisms of groups, as in the Levi statements of the
rational model; no topology is claimed for them. The statements concern the
connected group: the Levi subgroup `s.levi` of the disconnected group
$\mathrm O_{2m+2}$ (AGIKMS D.2.2) is not treated. Both the split case and the
nonsplit quasi-split case are covered; a wing exists only when $d$ is a square.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3: §1.2 for the
quasi-split even orthogonal groups, Appendix A.3 for their matrix realization,
§1.10 and §5 for the Levi subgroups
$\mathrm{GL}_{k_1}\times\dots\times\mathrm{GL}_{k_t}\times G_0$ of standard
parabolic subgroups, and §6.4 for a standard parabolic subgroup as the
stabilizer of a totally isotropic subspace.
