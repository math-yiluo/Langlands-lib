# Coroot equations for the intersections in (20)

`DescentCorootData` specifies the lattice comparisons used just after
(20) in Waldspurger, §6.3 p. 170. The following table gives the intended
specialization of the based data. The statement applies to any placements
and actions satisfying the displayed structure's fields.

| Datum | Role |
|---|---|
| `D` | Ambient datum on the unbarred side |
| `Dbar` | Barred simply connected datum, with adjoint dual |
| `E`, `L` | $M'_\epsilon$, $L_\epsilon$ |
| `H` | $\bar L_{\rm sc}[\bar s']$ |
| `A`, `B` | Simply connected covers of the derived groups on the two sides of the nonstandard comparison |

Use $Y_K$ for the cocharacter lattice of $K$ and $q_K$ for the
character map of its placement. The unbarred placements `iE`, `iL`
are `DualTorusPlacement`s. They require only surjections on character
lattices. The barred placement `iH` is a `DualPlacement` of dual groups.
The isomorphism $u:Y_L\to Y_E$ respects
restriction from the ambient torus. The isomorphism $v:Y_H\to Y_{\rm bar}$
inverts $q_H$. The integral map $f:Y_{\rm bar}\to Y_D$ defines the
projection to the barred dual torus by precomposition. Both $u$ and
$q_E f v$ intertwine the given actions of a common finite group with
the action on $Y_E$.

The injections $e_1:Y_A\to Y_E$ and $e_2:Y_B\to Y_{\rm bar}$ identify
the coroot sets of $A,B$ with those of $L,H$ transported by $u,v$.
The map $e_1$ respects the first action of `ρ` and sends the first
Levi coroot set onto the coroot set of $E$. On integral elements of
$Y_B$ the rational map $e_{1,\mathbf Q}\,\psi_*^{-1}$ agrees with
$q_E f e_2$. This is the character interpretation of $j_*^{-1}$
on the second coroot lattice. `standard` records compatible positive
systems and a common Levi face as in `StandardCorootPair`.

Write $T_0$ for the identity component of the placed fixed centre of
$E$. In its character lattice `FixedCenterCharacters.X`, `S₁` and `S₂`
are the images of the two integral coroot lattices under restriction
after $e_1$ and $q_E f e_2$, respectively. `DescentCorootAnnihilatorsStatement`
asserts that evaluation embeds the complex points with image $T_0$,
and carries the two annihilators onto
$$
Z_{\widehat L}^{\Gamma}\cap T_0,\qquad
\widehat\tau_{\rm ad}^{-1}(Z_{\widehat H}^{\Gamma})\cap T_0,
$$
where the centres are placed by `iL`, `iH` and the projection is
`dualProjection f`. In particular, the second intersection uses the
full fixed centre. The equivariance of $q_E f v$ accounts for the
fixed point condition once one restricts to $T_0$.

Source `waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§6.3 p. 170 from (20) through the two tests for membership by kernels
of characters. The lattice maps and placement equations express these
comparisons on the common dual tori.
