# The lower blocks of the two pinned representatives

`Langlands.Endoscopy.Tempered.pinnedIncidence` proves
`PinnedIncidenceStatement` by applying
[`gradedIncidence`](GradedIncidenceProof.md) twice. In both models
the criterion for $x$ to lie in the closure of the square ray through
$X$ is equality of the entries of $g\cdot X$ and $x$ for $l_j<l_i$,
for some $g$ in the group. Here $l$ is the level function for the model.

In each case `adjointChart` with scale one supplies the exponential chart
and the symmetric nondegenerate invariant form. The projection formulas
supply the commutator $D=[x,-]$ and the second equality in
$$
\beta(y,Dw)=\beta(Dw,y)=-\beta(Dy,w),
$$
where the first equality is symmetry. The projection $q$ keeps the
entries with $l_i<l_j$ and kills the kernel of $D$. Thus $Dy=0$ implies
that $y$ is block lower triangular. The scalar commutation required by
the criterion follows from `evenAction` and `unitaryAction`.

In the orthogonal case `evenShift` puts every nonzero entry of the
half-shift in degree one. The grading from `evenDirections` uses the same
level function as `evenProjection`. It multiplies entry $ij$ by
$t^{2l_i}/t^{2l_j}$. Both axes of the binary plane have level $m$,
so the test imposes no equality within that block.

In the unitary case set $l_i=i$. The theorem
`unitaryProjection` identifies the opposite element with the matrix of
subdiagonal ones, making the degree condition immediate. Choose a
nontrivial unitary additive character to apply `signedDirections` to
the conjugation of the quadratic extension. The resulting cocharacter
is fixed by the unitary involution. By `mem_groupOf_iff_fixed` it takes
values in the unitary group and still acts by $t^{2i}/t^{2j}$ on entry
$ij$. Hence the test prescribes one immediately below the diagonal and
zero farther below it.
