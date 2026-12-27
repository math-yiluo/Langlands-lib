# The trivial group and the special orthogonal plane

## Zero torus coordinates

`bcParameter_zero` proves that the diagonal Weil homomorphism for the empty
tuple is trivial in either family. A function on the empty index set is the
unit and the diagonal homomorphism preserves the unit. Thus
`IsBCParameter.eq_one` gives literal equality with the trivial homomorphism
for any parameter of a representation of $\mathrm{Sp}_0$ or $\mathrm{SO}_1$,
since conjugation fixes the identity.

## The hyperbolic plane

For a special orthogonal matrix $A=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$
in the split plane, the defining form has entries $J_{12}=J_{21}=1$ and zero
diagonal. `plane_entries` expands $A^tJA=J$ and $\det A=1$. Adding
$ad+bc=1$ and $ad-bc=1$ gives $ad=1$. Multiplying $2ac=0$ by $d$ and
$2bd=0$ by $a$ shows $c=b=0$.

Consequently `planeUnit` extracts the unit with value $a$ and inverse $d$.
`planeDiagonal` is the even parameter of the identity character. It sends
$t$ to $\operatorname{diag}(t,t^{-1})$. Evaluating the four entries checks
both inverse identities and gives `planeEquiv`, a multiplicative equivalence
from $\mathbb C^\times$ onto $\mathrm{SO}_2(\mathbb C)$. It is continuous by
continuity of this parameter, and the inverse is continuous by the two
diagonal coordinate projections.

## The two conjugacy conventions

`evenParameter_plane` identifies the parameter on a one-character tuple with
the character followed by `planeDiagonal`. Since the group is commutative,
`conjugateIn_plane_iff` reduces special orthogonal conjugacy to equality.
`isEvenParameter_plane_iff` therefore identifies a parameter of a Hilbert
representation with the inducing character under `planeUnit`, retaining the
unitary principal series equivalence. With the principal series disjointness
hypothesis, `IsEvenParameter.eq_plane` gives uniqueness as a homomorphism.
The computation does not establish tempered presentation or disjointness.

The middle reflection inverts the sole coordinate by
`outerReflection_conj_diagonal`. Surjectivity of `planeEquiv` extends this
formula to the entire group in `evenReflect_plane`. `epsilon_cover` writes
any orthogonal matrix as a special one or the reflection times a special
one. Removing the inner conjugation in each case proves
`conjugateIn_plane_orthogonal_iff`. The full orbit consists of the character
and its inverse, which may coincide. The converse uses the identity and the
middle reflection as explicit conjugators.
