# Transport of the full even orthogonal Levis

`Langlands.Endoscopy.ClassicalTits.Even.fullGeometry` proves
`FullGeometryStatement` for the full even orthogonal group. It applies
`fullGeometry_of_connected` to the geometry of the special orthogonal group
(`geometry`), the comparison of the full matrix models (`fullComparison`)
and the reflection in the last plane (`epsilon`).

The rightmost factor in the lift of a
negative-determinant element follows Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, §1.7, pp. 23–24, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The criterion for carrying the full Levis below is derived for the flags
and levels of [TitsEvenFull](TitsEvenFull.md).

## Connected parts and cocharacters

Write $M_s$ for `fullM s`. Call the flag extended if it has no wing or its
last cut is $m$. Use the isomorphism of `FullComparisonStatement` to read
`EvenOrthogonal.parabolicComponentStatement` and
`EvenOrthogonal.standardFlagStatement` in matrix coordinates. On the
special group this isomorphism agrees with `Comparison.specialEquiv` by
comparison of all entries. Thus `standardParabolic_M` identifies the
connected part $M_s^\circ$ with the standard special orthogonal Levi. If
the flag is extended then $M_s$ is the union of $M_s^\circ$ and
$M_s^\circ\epsilon$. Otherwise $M_s=M_s^\circ$. In all cases conjugation
by $\epsilon$ takes $M_s^\circ$ onto $M_{s.\mathrm{flip}}^\circ$.

The full frame is faithful by injectivity of scalar extension and
conjugation by the splitting matrix. The extension bit leaves the standard
level and its split central lattice unchanged. A cocharacter furnished by
the connected geometry includes into $M_s$ and commutes with $M_s^\circ$.
At $-1$ it also commutes with $\epsilon$. Indeed `matrix_mul_torus` changes
the last exponent to its negative, which gives the same power of $-1$.
The component decomposition proves centrality at $-1$ in $M_s$, including
the case of a residual $\mathrm O_2$. Conversely a cocharacter satisfying
`Frame.Represents` lands in the connected part and commutes there with
every element. Restricting its codomain gives a representative for the
special group, so `Frame.Exhausts` for that group gives the required
lattice membership.

## Representatives of both parities

Let $n=m+1$ and let $\sigma$ change the last sign. It preserves the type
$D$ positive system by exchanging the sums and differences ending at the
last index. It commutes with the Galois generator and carries the level of
$s.\mathrm{flip}$ to the level of $s$. Without a wing the last entry is
zero. With a wing its image is one of the two roots $r,-r$, and negating
the wing interchanges them. Orthogonality of the signed action now makes
$\sigma$ relative from the flipped flag to $s$, as proved in
`FullGeometry.flip_relative`.

For a relative signed permutation $a$ from $s$ to $t$ of even parity,
include its connected lift into the full group. For odd parity, lift
$a\sigma$ from the flipped flag to $t$ in the special group and multiply
on the right by $\epsilon$. The component formula `Pinning.matrix_component`
shows that the resulting element $g$ reads as the prescribed matrix of
$a$. It has the indicated determinant component and carries the connected
Levis. Conjugation preserves determinant, so this also gives the membership
equivalence of `Frame.CarriesConnected` for arbitrary elements of the full
group.

## When the full Levis transport

Conjugation carrying $M_s$ onto $M_t$ must preserve the extension bit by
preservation of determinant. If both are extended and the underlying
permutation fixes the last axis, $a$ commutes with $\sigma$. Their
prescribed matrices commute too. In either product the returning set of
coroots is empty because $\sigma$ preserves positivity, so `matrixProduct`
gives the same product in both orders. By faithfulness $g$ commutes with
$\epsilon$. The component decomposition then gives transport in both
directions. When neither flag is extended the connected transport suffices.

For necessity suppose both flags are extended and $gM_sg^{-1}=M_t$. Then
$y=\epsilon^{-1}g\epsilon g^{-1}$ lies in $M_t$ and has determinant one.
The target level $x$ lies in its own split central lattice by descent and
the definition of the Levi coroots. Thus $y$ commutes with the cocharacter
of $x$ evaluated at $2$. Intertwine the cocharacter of $a^{-1}x$ at $2$
through the two sides of $g\epsilon=\epsilon y g$. By `matrix_mul_torus`
and cancellation the diagonals for $a\sigma a^{-1}x$ and $\sigma x$
agree. Powers of $2$ distinguish integer exponents in characteristic zero,
so

$$a\sigma a^{-1}x=\sigma x.$$

If $i$ is the last index and $j=a.\mathrm{perm}(i)\ne i$, the two sides
change signs at different indices. Hence $x_j=x_i=0$, and both $e_j-e_i$
and $e_j+e_i$ are positive target Levi coroots. Use the height vector
$\rho=(n,n-1,\ldots,1)$. Every positive target Levi coroot pairs strictly
positively with $a\rho$, since $a$ carries the source positive Levi
coroots onto them. The two displayed coroots force
$(a\rho)_j>|(a\rho)_i|$, impossible because the absolute value at $j$ is
$1$ and the absolute value at $i$ is larger. This proves exactly the last
axis condition of `Levi.FullRelative`. The argument uses only the given
Levi equalities of the two parabolics.
