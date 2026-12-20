# Real coordinate charts for the product groups

The coordinate equations of `ProductGlobalization.RealIdentification`
reduce existence to one sign test. Write $d_v$ for `realUnit v δ`, the
image of the discriminant parameter in the real completion, and $t$ for
`Shape.realSign`, the real unit $1$ or $-1$ associated with the product
of the determinant signs. `RealIdentification.nonempty_iff` says that a
chart exists precisely when

$$
 N_O\text{ even}\quad\Longrightarrow\quad d_v/t>0.
$$

The proof works directly with the matrix and form models in `SplitBC`
and `EvenOrthogonal`.

## Split groups

For a field isomorphism $e:F\to L$, `SplitChart.equiv` acts entrywise
on split symplectic or odd special orthogonal matrices. The entries of
the antidiagonal Gram matrix are $0,1,-1$, so the form equation is preserved.
The determinant-one equation in the odd orthogonal case is preserved by
functoriality of the determinant. The inverse is entrywise transport by
$e^{-1}$. Applying this to `realChart v` gives `SplitChart.canonical`.

## The even orthogonal factor

Given $a\in L^\times$ with $a^2 t=e(d)$, `EvenChart.space` is the
semilinear map obtained by applying $e$ coordinatewise and multiplying
only the last trace-zero coordinate by $a$. It carries the pairing with
last plane $\langle 2,-2d\rangle$ to the pairing with last plane
$\langle 2,-2t\rangle$ after applying $e$ to its value. This follows by
substitution, since the hyperbolic coordinates are unchanged apart from
field transport. Conjugation therefore identifies the full isometry groups.

Let $D$ be the diagonal rescaling matrix. Evaluating the intertwining
equation on the individual coordinate vectors gives the entries of
$g'D=D e(g)$ in `EvenChart.fullEquiv_entries`. Taking determinants and
cancelling the nonzero determinant of $D$ shows that the determinant of
$g'$ is the image of the determinant of $g$. Hence the isomorphism
restricts to the special groups. `EvenChart.ofScale` records this
restriction with exactly the required entry equations.

At a real place `RealIdentification.ofPositive` uses the positive square
root of $d_v/t$ for the scale when the orthogonal dimension is even.
Conversely the square of any permitted scale is that ratio and is strictly
positive. In odd dimension the construction needs only the split charts.
