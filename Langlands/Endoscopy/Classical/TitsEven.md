# Tits lifts for the quasi-split special orthogonal groups of even dimension

The module `Langlands.Endoscopy.Classical.TitsEven` specializes the frame
language of `TitsProduct` to the matrix model
`EvenOrthogonal.MatrixModel.points m d` of the quasi-split group
$\mathrm{SO}_{2m+2}$ over a p-adic field $F$. This group preserves the
quadratic form $H^m \perp \langle 2, -2d\rangle$ of AGIKMS §1.2, pp. 16–17,
written in the coordinates of A.3, pp. 140–142. The declarations lie in the
namespace `Langlands.Endoscopy.ClassicalTits.Even`.

## Split coordinates

Let $K$ be a field over $F$ and $r \in K$ with $r^2 = d$. `root_ne_zero`
shows $r \neq 0$. `splitting m d r hr` is `wingBasis m r` over $K$. It keeps
the hyperbolic coordinates and sends the two middle axes to
$\tfrac12 e_{\mathrm{mid}} \pm \tfrac1{2r} e_{\mathrm{mid}'}$. In this basis
the form becomes the antidiagonal form of ones, the split form of A.3.
`frame m d r hr` reads $g$ as
$\mathrm{splitting}^{-1} \cdot g \cdot \mathrm{splitting}$ over $K$. Its
connected part is the whole group, and outer elements are excluded
(`both := false`).

## Levels

For a standard flag $s$, the level `level s r` is the negative of
`SplitBC.cutLabel .sp (cells s)` on the first $m+1$ rows.
`cells s` is `s.cuts.widen` without wing and `s.cuts.finish` with a wing.
The sign of the last entry changes when the flag is `Turned`. This means
its wing is the root $-r$ rather than $r$. Without a wing, the level is
positive and decreasing on the GL blocks and zero on the residual axes; this
makes it dominant. With a wing, the last block contains the axis $m$. The
sign change makes the level cut out the Levi of the turned wing. Both signs
of the last entry are dominant in type $D$. The Galois
generator is the identity when $d$ is a square in $F$ and the change of
sign of the last coordinate (`swapLast`) otherwise. This is the
quasi-split $*$-action of type $D$.

## Statements

`GeometryStatement` asserts, for all $F$, $m$, $d$, $K$ of characteristic
zero, every root $r$ of $d$ in $K$ and every standard flag $s$:

* `frame` realizes `level s r` with `standardParabolic F s`, in the sense of
  `Frame.Realizes` (faithful reading, dominance and descent, and split
  central cocharacters with the specified diagonal matrices and central
  values);
* `Frame.Exhausts`: an exponent vector realized as in `Frame.Represents`
  lies in the split central lattice;
* for every target flag $t$, `Frame.Transport`: every allowed relative
  signed permutation $a$ has an element of the rational group whose reading
  is `matrix .even K a`, carrying the source Levi onto the target Levi. Here
  allowed means an even number of sign changes.

`ClassifiesStatement` asserts `Frame.Classifies` for every pair of flags. The
rational elements carrying the Levi of $s$ onto that of $t$ are exactly the
products $N(a)\,m$ with $m$ in the Levi of $s$. Here $a$ is a unique
relative signed permutation with an even number of sign changes.

These assertions specialize the based representative and the split central
torus of AGIKMS §1.7, pp. 23–24, to the quasi-split even orthogonal group.
`correction` applies `product` from `TitsProduct` to three flags and two
relative signed permutations with an even number of sign changes. It needs
`ProductStatement` and `GeometryStatement`. The resulting
`GenericIntertwining.LiftProduct` on the standard parabolics records the
central discrepancy.
