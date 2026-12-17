# Flatness of simultaneous jet evaluation

In the proof of Proposition 5.7.2 of *Le lemme fondamental pour les algèbres
de Lie* (Publ. Math. IHÉS **111**, 2010, p. 103), Ngô uses surjectivity of
restriction to finitely many truncated discs for sufficiently large degree.
`flatJetEvaluation_of_interpolation` gives a geometric consequence for the
linear coefficient families of `JetInterpolation`. Every bound for simultaneous
interpolation works for flat evaluation, with a common jet length \(N\) and
the given trivializations on the discs. The theorem `linearFlatJetEvaluation`
applies this reduction to `linearJetInterpolation`, keeping its degree bound.

Fix the line bundle \(D\), the representing scheme \(A\), the field \(K\),
the discs and their trivializations. Write \(C=c(D)\) and let \(Y\) be affine
space over \(K\) with variables indexed by
\(\operatorname{Fin}(n)\times(J\times\operatorname{Fin}(N))\). The key step
is to lift the universal point of \(Y\). This gives a section of evaluation
\(f:A_K\to Y\). Subtraction on \(A_K\) then identifies every fibre with the
fibre over the jet of the zero section, compatibly in families.

## Evaluation on affine points

For a \(K\)-algebra \(R\) put \(T_R=R[[z]]/(z^N)\). In `JetFlat`, `coeffs`
identifies this ring as a set with the \(N\)-tuples in \(R\). Indeed, two
series have the same image exactly when their difference is divisible by
\(z^N\), and a finite sum of monomials realizes each tuple. Changing
coefficients commutes with this identification.

Each disc gives a map from \(\operatorname{Spec}T_R\) to the curve. By the
pullback adjunction and the trivialization, maps from this test scheme to
\(C\) over the curve correspond to \(J\)-tuples in \(T_R\) (`discEquiv`).
Taking coefficients on all discs gives the bijection `jetEquiv` with
\(Y(R)\). Its naturality in \(R\) is `jetEquiv_change`.

The representing isomorphism and base change identify a point of \(A_K(R)\)
with a section over \(X_R\). Restricting it along `toFamily` on each disc and
applying `jetEquiv` gives a natural map on affine points. In `exists_map`,
`AffinePoints.exists_over_hom` glues these maps to \(f\). Over a field
\(\Omega\) above \(K\), restriction here amounts to composing the extended
formal disc with the quotient to \(T_\Omega\). Thus the coordinates are
precisely the first \(N\) coefficients of `localArc` (`jetEquiv_field`).
`map_field` identifies the section attached to the pullback point with
`pointSection` and obtains the required polynomial evaluation formula.

## Lifting the universal jet

Over \(K\), interpolation and injectivity of `jetEquiv` give lifts of
arbitrary tuples of maps from the truncated discs to \(C\). To pass to
\(R\), use the natural equivalences of `LinearStructure` with families of
sections of the coefficient modules \(E_j=F_j\otimes D^{\otimes e_j}\).
These modules are quasi-coherent by local freeness of \(F_j\) and tensoring
with a line bundle. For each \(j\), put the desired sections over the
\(K\)-discs in component \(j\) and zeros in the others. Lift over \(K\)
and pull back to \(X_R\). Naturality gives a lift of the pulled back tuple
in component \(j\).

To see that these tuples generate all tuples over \(R\), first work on a
single disc. The affine description of pullback of a quasi-coherent module
by tensor product (`pullbackTensorMap_bijective`) gives `affine_induction`.
Every section over \(\operatorname{Spec}T_R\) is a sum of \(T_R\)-multiples
of pullbacks from \(\operatorname{Spec}T_K\). Expand each multiplier as
\(\sum_{m<N} r_m z^m\). Since \(z^m\) already comes from \(T_K\), it can
be absorbed into the original section (`disc_induction`). The remaining
scalars \(r_m\) act on global sections over \(X_R\). By adding lifts
supported on one disc at a time in the target, `lift_sections` obtains
every tuple. `lift_parameters` recombines the components through the linear
structure.

Apply this result with \(R=K[Y]\) to the tuple corresponding to the identity
of \(Y\). Its lift represents a morphism \(s:Y\to A_K\) with
\(f\circ s=\mathrm{id}_Y\) (`split_map`).

## Flatness by a pullback square

The linear structure gives natural subtraction and zero on points of
\(A_K\). Restriction of module sections preserves subtraction. Because jet
coordinates are bijective on the tuples of restrictions, `toSpace_diff`
gives
\[
  f(x-y)=f(0)\quad\Longleftrightarrow\quad f(x)=f(y).
\]
This uses only equality in the chosen coordinates, so it applies even when
the trivializations are nonlinear. `flat_of_sub` extends this test from
affine points to all test schemes by `AffinePoints.over_hom_ext`.

Put \(p(x)=s(f(x))-x\). The square with top map \(p:A_K\to A_K\), both
vertical maps \(f\), and bottom map \(Y\to Y\) constant at \(f(0)\) is a
pullback. Indeed, given \(a\) with \(f(a)=f(0)\) and a point \(b\) of
\(Y\), the unique point with \(p(x)=a\) and \(f(x)=b\) is \(x=s(b)-a\).
The displayed equivalence and \(u-(u-v)=v\) verify both equations and
uniqueness. Factoring the constant map through \(\operatorname{Spec}K\)
exhibits \(f\) as the base change along \(Y\to\operatorname{Spec}K\) of
the fibre over \(f(0)\). That fibre is flat over a field, so \(f\) is flat.
