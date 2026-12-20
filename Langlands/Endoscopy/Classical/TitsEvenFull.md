# Tits lifts for the full even orthogonal group and the reflection ε

The module `Langlands.Endoscopy.Classical.TitsEvenFull` treats the full
isometry group $\mathrm{O}_{2m+2}$ of the form of AGIKMS §1.2, pp. 16–17,
including its component of determinant $-1$, as on p. 24. The declarations
lie in the namespace `Langlands.Endoscopy.ClassicalTits.Even`.

## The matrix group and its link with the rational model

`fullPoints m d` is the group `UnitaryGroup.ofForm` of the Gram matrix
`gramUnit m d`, with the identity on coefficients. It contains the matrix
model `points m d` of $\mathrm{SO}_{2m+2}$ as `special m d`. The matrix
`epsilonMatrix m` is diagonal with $-1$ at `mid' m` and $1$ elsewhere. This
is the sign change of the trace-zero direction of the binary plane, the
matrix of `EvenOrthogonal.epsilon`.

`FullComparisonStatement` makes the link with the rational model
`EvenOrthogonal.full m d` explicit. It asserts an isomorphism
`e : EvenOrthogonal.full m d ≃* fullPoints m d` with the following
properties:

* the entry of `e g` at `(coord m i, coord m j)` is `EvenOrthogonal.matrix g i j`;
* `e` maps `EvenOrthogonal.special m d` onto `special m d`;
* `e (EvenOrthogonal.epsilon m d)` has the matrix `epsilonMatrix m`;
* for each standard flag $s$, `e` maps `s.parabolic` onto `fullP s` and
  `s.levi` onto `fullM s`.

The Library's `EvenOrthogonalLeviStatement` gives the corresponding
comparison for `special`.

## Parabolic subgroups of the full group

`stableFlag s` erases the wing of $s$ when the last cut is $m$. In that
case both flags have the same parabolic subgroup of $\mathrm{SO}_{2m+2}$,
and ε normalizes it. `fullP s`, `fullM s` and `fullN s` consist of the
elements of `fullPoints m d` lying in the conjugate by `basis (stableFlag s)`
of the parabolic, Levi and unipotent subgroup of the block shape of
`SplitBC.cutLabel .sp (cells (stableFlag s))`. Without wing, or with the last
cut at $m$, these subgroups contain ε. With a wing and an earlier last cut
they lie in $\mathrm{SO}_{2m+2}$. A totally isotropic subspace of half
dimension is preserved only by elements of determinant one.

`FullParabolicStatement` asserts that `fullP s`, `fullM s` and `fullN s`
form a semidirect decomposition with closed `fullN s`. `fullParabolic`
assembles them into a `GenericIntertwining.Parabolic`.

## The reflection ε and the frame

`EpsilonStatement` asserts that the element of `fullPoints m d` with matrix
`epsilonMatrix m` has the following properties:

* it lies outside `special m d` and has order two;
* it lies in `fullM s` for every flag without wing or with last cut $m$;
* in the split coordinates of any root $r$ of $d$ it reads as the exchange
  of the two middle axes. This is `componentMatrix K .even (swapLast (m + 1))`,
  equal to `matrix .even K (swapLast (m + 1))`.

So the representative of an outer relative element factors through this
choice of ε.

`fullFrame m d r hr` reads `fullPoints m d` in the split coordinates
`splitting m d r hr` of `TitsEven`. Its connected part is `special m d`, and
it allows both components (`both := true`). `fullLevel s r` is `level s r`
with `extended` true exactly when the Levi `fullM s` contains ε. This holds
without wing or with last cut $m$.

## Statements

`FullGeometryStatement` takes every parabolic $D$ of `fullPoints m d` with
Levi `fullM s`. It asserts that `fullFrame` realizes `fullLevel s r` with
$D$ and that `Frame.Exhausts` holds. It also asserts `Frame.Transport` to
every such parabolic $E$ with Levi `fullM t`. The relative signed
permutations may have either parity: those with an odd number of sign
changes have representatives in the component of ε. The transport
condition `Frame.Carries` on the full Levis corresponds to
`Levi.FullRelative`.

`FullClassifiesStatement` asserts `Frame.Classifies` for these frames and
levels. The rational elements carrying the connected Levi of $s$ onto that
of $t$ are exactly the products $N(a)\,m$, with $a$ a unique relative
signed permutation of either parity and $m$ in the connected Levi of $s$.

`fullCorrection` applies `product` from `TitsProduct` to three flags and
two relative signed permutations satisfying `Levi.FullRelative`. It needs
`ProductStatement`, `FullParabolicStatement` and `FullGeometryStatement`.
The central discrepancy then lies in the full source Levi, which may
contain a residual $\mathrm{O}_2$.
