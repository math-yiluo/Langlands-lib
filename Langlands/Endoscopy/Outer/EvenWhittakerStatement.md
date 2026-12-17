# The standard even orthogonal Whittaker character

Use the `EvenOrthogonal` model on $m$ hyperbolic planes and the middle plane
with pairing $2xx'-2dyy'$. The full group has degree $2(m+1)$ on this space.
Over a splitting field with $r^2=d$, the two middle coordinates are $x+ry$
and $x-ry$. The involution `epsilon` fixes $x$ and negates $y$.

## Rational coordinates

Give the two middle axes the same grade $m$. On the outer axes the grades
in matrix order are $0,\ldots,m-1$ on the left and $m+1,\ldots,2m$ on the
right. `unipotent m d` consists of the elements $g$ of determinant one for
which $g-1$ and $g^{-1}-1$ strictly lower grades. This definition makes it a
subgroup of the full group. Products preserve the condition because the
product of two strictly lowering matrices lowers by at least two grades.
The same calculation gives additivity of the entries one grade apart.

For $i$ from $0$ to $m-1$, take the entry of $g$ in the $i$th left row and
the next left column, ending at the middle $x$-axis. Their sum is
`whittakerSum g`. The homomorphism `whittaker m d ψ` is $\psi$ applied to
this sum, with values in $\mathbb C^\times$. For $m=0$ the sum is empty.
Use a nontrivial continuous additive character for the local Whittaker datum.
Additivity and the comparison below work for any additive character.

## Comparison to the pinning

`EvenWhittakerStatement` asks for invariance of the subgroup and character
under `epsilon`, and the value formula above. Over any Galois extension
containing a square root of $d$ it identifies membership in the subgroup
with upper unitriangularity of `sourceMatrix r g` in the order `position m`.
It also identifies the image of the rational sum with `splitSum` for every
$g$ in the full group.

In the split matrix the entries just above the diagonal before the fork
are unchanged. The last left row has two simple-root entries in the middle
columns. Their sum is the rational entry in the $x$-column, since the
change of basis sends $(1,0)$ to $(1,1)$. This uses the coefficient $+1$
in the left row of each of the two pinned root vectors. The middle swap
exchanges these entries. In the nonsplit case their sum is the field
trace of one of the conjugate entries. Upper unitriangularity in split
coordinates forces the middle block to be the identity by preservation of
the hyperbolic pairing there. The field has characteristic zero, with no
restriction on the residue characteristic.

The formulas use the standard splitting and reflection of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.2 p. 17,
§2.1 p. 34 and §A.3 pp. 141–142, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The comparison is a deduction in the rational model of `EvenOrthogonal`.
The rescaled splittings with adjusted reflection on p. 142 are outside this
comparison.
