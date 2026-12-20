# Root fields of the classical block reflection

`Langlands.Endoscopy.ClassicalReflection` works in the explicit based root
data of the quasi-split groups. The roots here belong to the original group.
`k` is the size of the outer GL block and `r` the number of remaining split
hyperbolic pairs. The nonsplit even orthogonal group retains an anisotropic
plane. `Family.residual` gives the standard **dual** dimension $N_0$.

| Family | Indivisible single-axis root | $N_0$ | Splitting extension if nontrivial |
|---|---|---|---|
| `sp` | $2e_i$ | $2r+1$ | |
| `oddSO` | $e_i$ | $2r$ | |
| `evenSO` | none | $2r$ | |
| `outerD` | $e_i$ | $2r+2$ | discriminant field $K$ |
| `evenU` | $2e_i$ | $2r$ | $E$ |
| `oddU` | $e_i$ | $2r+1$ | $E$ |

## The inversion set

The other positive reduced roots are $e_i\pm e_j$ for $i<j$. `Positive`
writes this list and the single-axis list by positions in the two blocks.
The signed permutation `reflect` sends the first block to its reversed
negative and fixes the residual coordinates. We use the full orthogonal
reflection convention. In split even type the determinant-one representative
obtained by the final diagram involution for odd $k$ gives the same signs,
since this involution preserves the chosen positive system. When the middle
space is empty this also accounts for the change of target parabolic.

`evaluate` pairs a root with a cocharacter. `positive`, `internal_positive`
and `transverse_negative` test on the strictly descending positive sequence
$k+r,\ldots,1$ and its reflected sequence. Thus outer differences and all
residual positive roots stay positive. Outer sums, both signs of each mixed
pair and every outer axis are inverted. `inversionsEquiv` identifies the
negative images in the radical with precisely this last list for **any**
choice of additional internal roots, including a residual refinement.

## Absolute lifts and fields

`Torus` uses coordinates $x_i$ with extra slots $y_i$ for the reflected
positions of a unitary group and $z$ for the middle position of odd unitary
or the last absolute coordinate of nonsplit D. Unused slots have zero
coefficients in all roots. The action `starAction` interchanges the two
unitary sides with negation and negates the middle coordinate. In nonsplit D
it just negates $z$. It fixes `includeSplit`, given by $y=-x,z=0$.

`restriction` checks the absolute lift against the relative root.
`cartan_self` and `cartan_star` evaluate the lift on its coroot and on the
Galois transform of this coroot. `stabilizer` computes the simple root's
stabilizer for the action through a quadratic character, with `true` denoting
the nonidentity element. The field identification uses the following
simply connected rank-one **based diagrams**. The computation operates
on this root datum and does not construct group scheme isomorphisms.

| Conjugate Cartan entry | Diagram and action | Rank-one type and fields of §1.7 |
|---|---|---|
| $2$ | fixed $A_1$ | $\mathrm{SL}_2$ over $F$ |
| $0$ | exchanged $A_1\times A_1$ | restriction of $\mathrm{SL}_2$ from the quadratic field |
| $-1$ | exchanged nodes of $A_2$ | $\mathrm{SU}(2,1)$ with $F_a=F,E_a=E$ |

Indeed the fixed node has full stabilizer, and each exchanged node has the
kernel of the splitting character as stabilizer. In the disconnected diagram
the two factors descend by permutation. In the linked diagram their common
component descends over $F$ with the unitary involution. This last case
occurs precisely for the odd unitary axis. The roots $x_i-z,z-y_i$ add to
$x_i-y_i$ (`linked_sum`), restricting to twice the same relative root.

## Multiplicities

`prod_diagram` allows arbitrary values at the three diagrams. There are
$k(k-1)/2+2kr$ two-index inversions, exchanged in unitary type and fixed
otherwise. The $k$ axes, when present, are exchanged in nonsplit D, linked
in odd unitary type and fixed otherwise. `rankOne` assigns the §1.7 factor
$b,q,q^2 b^{-1}$ respectively to fixed, exchanged and linked diagrams,
where $b$ is the trivial extension constant and $q$ the quadratic one.
`weyl_refine` keeps even $b$ arbitrary. With $b=1$, `weyl_eq` gives $q^k$
in nonsplit D, $q^{kN_0+k(k-1)/2}$ in even unitary type,
$q^{kN_0+k(k+1)/2}$ in odd unitary type and one otherwise.
This product counts reduced roots. The mixed induction correction of Lemma
2.2.2 uses only the dimension $kN_0$ over $E$, where $E=F$ outside unitary
type, including nonsplit D.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See §1.5 pp. 19–20 for dimensions, §1.7 p. 25 for the two products,
§2.2 pp. 39–40 for the orthogonal convention and induction correction,
A.3 pp. 140–142 for the root coordinates and A.5 pp. 147–148 for the
reflection and exponents. The integral cocharacter tests and the conjugate
Cartan computation derive the exponents in these coordinates.
