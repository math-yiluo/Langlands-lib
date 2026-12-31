# Which representative is connected?

`Langlands.Endoscopy.Tempered.OrderedConnectedStatement` is a derived comparison of
two choices of coordinates on the **same** induction. In even orthogonal groups a
word of determinant one can have an ordered Weyl representative of determinant
minus one. In this case use the residual shift before forming the connected row.
The statement specifies the change of both maps and the resulting traces. It
does not assert existence of a global comparison or a system of normalized
intertwiners.

## Source and domain

In [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
§§1.2 and 1.5 (pp. 16–17, 20–21) fix the groups, discriminant and
determinant convention. In §1.10 (pp. 29–31), Remark 1.10.1 computes the
sign of an odd flip. The normalizer for the full orthogonal group includes
the residual component as well as flips and permutations. On good
occurrences the image of a word \(z=(w,s_0)\) is
\[
  u(z)=\operatorname{pad}(s_0)+u(w,0).
\]
The paired operator uses a single extension map on the inducing space.
See also §§6.2–6.3 (pp. 104–106) for the residual generator and the
value of the composite on a section.

Appendix D.2 (pp. 181–182), in particular Remark D.2.2, takes a proper
parabolic, a tempered Levi parameter, a normalizer element for the
**connected** group and tests on the connected group. In the orthogonal
modification the trace still sums over fixed inducing classes with the full
index denominator, here \(1/2\). The connected normalizer condition applies
to the entire element. It imposes no separate determinant-one condition on
each factor. The proportionality and packet hypotheses and the generic
scalar required for Theorem D.2.1 are additional inputs. The all-test
comparison below just identifies two expressions for the *source*. It
does not extend the support of a transfer identity.

## A rank-one test in dimension four

Work over \(F=\mathbb Q_p\) for odd \(p\). Take distinct nontrivial quadratic
characters \(a,b\), for example the unramified quadratic and a ramified
quadratic, viewed also on the Weil group. Then \(\eta=ab\ne1\).
With both \(\mathrm{SL}_2\) factors trivial, take
\[
 \phi_0=a\oplus b,\qquad \phi=1\oplus\phi_0\oplus1 .
\]
Both determinants are \(\eta\). Use the nonsplit quasi-split group
\(\mathrm O_4^\eta\) on a hyperbolic plane plus the norm plane of the
quadratic field of \(\eta\). Indeed, for a defining nonsquare \(d\), the
two planes have matrices of determinant \(-1\) and \(-d\) up to squares,
so both the four-space and the residual plane have signed discriminant
\(d\). The stabilizer of an isotropic line has Levi
\(\mathrm{GL}_1\times\mathrm O_2^\eta\). The connected residual torus is
anisotropic. The residual degree is two, so the boundary condition in
`PacketTable.Presentation` for `Index.splitEven 0` is inapplicable.

The three lines \(1,a,b\) are distinct bounded orthogonal simples.
In `WeakGlobalization.LocalData` notation the ranks are all one, the
multiplicities are \((2,1,1)\), the inducing counts \((1,0,0)\) and the
discrete remainders \((0,1,1)\). These give the multisets of
`TablePlace.StandardRow` with standard degree four. The connected Levi is
a torus, so the Levi parameter is discrete there. The ambient parameter
is tempered with one double. Its Arthur element is zero.

Flip the unique GL slot and take \(s_0=e_a\). On the dual space interchange
the two trivial lines in a hyperbolic basis and negate the \(a\)-line.
The product commutes with the parameter, normalizes the split dual torus
and has determinant one. Each factor has determinant minus one. After
collapsing occurrences the vector \((1,1,0)\) lies in `Signs.raw`, and
differs from zero and from the scalar \((0,1,1)\). The multiplicities satisfy
`Signs.Pattern .regular`. The word meets `TablePlace.Reflects` and the reflection test
in `Signs.InSum` through this representative. The two eigenspaces give
\(1\oplus b\) and \(1\oplus a\), each of degree two. On the one-dimensional
relative split space \(w=-1\), so \(\det(1-w)=2\). This is regularity in
the weak comparison. Analytic regularity at zero is the separate tempered
normalization in §1.7, p. 25.

On the group of points let \(x\) exchange the isotropic lines and act
trivially on the norm plane. Even allowing another representative for the
same ordered generator cannot repair its sign. Inverting the split
\(\mathrm{GL}_1\) exchanges the two weight lines with reciprocal scalars
and preserves their weight-zero complement. The determinant on the
hyperbolic plane is \(-1\). Commuting with the **full** residual group on
the complement forces a scalar there. Indeed a norm-one rotation other
than \(\pm1\) generates the quadratic field as an algebra, and commuting
also with field conjugation leaves only base-field scalars. An isometric
scalar is \(\pm1\), of determinant \(+1\) on this plane.

Let \(e\) act by field conjugation on the norm plane and trivially on the
hyperbolic plane. It realizes the outside residual component and inverts
the connected residual torus. Then \(ex=xe\) belongs to
\(\mathrm{SO}_4^\eta(F)\). The GL character is trivial and the residual
action on the full residual group is inner, so every such full inducing
class is fixed. Thus the local word is allowed. `CriticalRow.connected`
fails for the ordered \(x\) and holds for \(ex\). Conversely \(ex\) does
not centralize the full residual group, as `OrderedLifts.Generators`
requires of the bare flip. This example checks the local sign and
regularity conditions. A `CriticalRow` also requires global data, and
membership in the chosen `CriticalDomain` must still be supplied.

## One change for all words

Write \(P\) for the original `TablePlace` and \(I\) for the family of
`OrderedSwap.Reflections`. `Operators.lift` and `Operators.normalized`
take only \(w\). Thus `OrderedConnected.correction` uses the sign of
\(u(w,0)\). It takes the prescribed outside involution for an odd sign
when `OrderedSwap.Outer` holds at the residual key, and one otherwise.
For \(u(z)\) in `family.plus`, the signs of \(u(w,0)\) and \(s_0\)
agree by linearity and `BlockInclusion.det_pad` using `Presentation.keeps`.
Hence the correction equals `OrderedSwap.shift I P.p.residual P.z.s₀`.
Only the invariance assertions need to apply away from total plus.

Put \(m=(1,\epsilon)\) for this correction in Levi coordinates and \(e\)
for its image. `move` replaces \(x\) by \(y=ex\) and the action by
\(\operatorname{Ad}(m)\circ w\). In the index-two ambient case the
statement uses two explicit readings of components. Membership of \(x\)
in \(H=P.H\) must read the pure Weyl sign and membership of \(e\) must
read the residual sign. Then \(y\in H\), and \(x\in H\) exactly for a
plus residual sign. Ordered conjugation by itself supplies neither
reading. Alternatively, given `S.ε` equal to the specified shift,
the statement identifies \(y\) with `S.corrected`. The positive-degree
even orthogonal conclusion of `SignedWordSignStatement` can then be used
directly with its `TensorCatalog` and `TablePlace.FullWordFrame` hypotheses.

For each actual class \(c\), write \(\pi\) for its inducing representation,
\(\sigma=w\pi\), \(N\) for its normalized operator and \(E\) for its
extension at the original residual quotient label. `changeTranslate`
identifies the old translate with the new one by \(\sigma(m^{-1})\).
`operators` inflates this equivalence after \(N\) and precomposes \(E\)
with its inverse. Thus the statement compares
\[
 N'f(g)=\sigma(m^{-1})Nf(g),\qquad
 E'=E\sigma(m)=\pi(m)E,\qquad E'N'=EN .
\]
The middle expression is `Operators.shifted`. The last equation means
composition on section values. It gives equal self-maps and equal
`BaseChange.twistedDistribution` on each class, hence equal `Operators.value`
with the same Haar measure, denominator and repetitions. In particular it
applies to `P.extend f`. For any supplied `GenericRealization` and generic
lift representing \(y\), the new normalized values use that realization's
family and scalar. The extension agrees as a linear map and the self-map
agrees via `toD`, as in `shiftedRealization`. The algebraic construction
alone imposes no analytic normalization on an arbitrary table.

## Using the comparison

1. Keep `CoTempered.OrderedLifts.Generators` and `OrderedLiftsStatement`
   on \(P\). The signed action fixes \(m\). Thus \(ex=xe\) and
   \(\sigma(m)=\pi(m)\). For `CoTempered.PacketCoordinates.LiftData`,
   require `shift` at the given residual quotient label to equal the
   parabolic lift of \(m\). Then `extension` and `raw` have precisely the
   displayed right-shift formulas, since the parabolic projection is a
   left inverse to the Levi section. The equality of shifts is essential.
   `OrderedSignedSourceStatement` identifies `S.ε` with the ordered shift.
   The representative in `ArthurActionStatement` is then \(y\) by
   `GenericModel.lift_eq` and `GenericRealization.rep_eq`.
2. Use `OrderedConnected.system L J` with one family \(J\) for all tables.
   For a `CriticalSite` the place of `OrderedConnected.site J` is
   `Q = OrderedConnected.place P I` with \(I\) from the same family.
   Form `CriticalRow` at \(Q\), using \(y\) for `connected`. Use a
   `CriticalDomain` on that system for `CriticalStepStatement`, with
   the specified sources and the same later and spectral predicates.
   For the resulting `Comparisons` argument, equality of `componentClaims`
   identifies `Below` in the two systems. Indeed `ALIR` uses the values,
   `Scalar` uses the self-maps and the induction spaces are unchanged.
   This also identifies the relations used by `CriticalSite.Lower`.
   `criticalFinite` passes this row's membership to `FiniteWeakStatement`.
   No identification of two independently chosen domains is implied.
3. Both `FiniteLocal.Cover.D` and `FiniteLocal.Inside.D` require
   `FiniteLocal.Line.lift` through `FiniteLocal.Selection`. Thus
   `TablePlace.SelectedSource.Geometry` at \(P\) would already force the
   old membership. `ArthurConstituentStatement` remains applicable with
   that hypothesis. In the mixed case take the full Whittaker equation
   from the first clause of `TablePlace.GenericActions` at \(P\), for
   example via `ArthurActionStatement` with its chart and cell inputs.
   Supply `Geometry` at \(Q\), including selection for the changed lifts
   and both changed maps, and compact open cofinality in the Levi.
   The comparison gives `SelectedSource.Conditions` at \(Q\), using
   the original full equation at the selected subgroup and character.
   `SelectedActionStatement` can now be used there. In
   `TablePlace.SelectedTarget.FiniteRows.lift` use the same \(y\).
   With the remaining admissibility, presentation, test and finite row
   data, `SelectedFiniteStatement` at \(Q\) yields
   `InducedLabels.Supported` there. The stated equivalence returns it
   to \(P\) for `PacketReturnStatement`.

The original restricted criteria remain unchanged. Equality of the
paired operators does not supply the separate connected integrals,
the selected test, the global rows or the ordered generator laws on \(Q\).
