# The compact adjacent intertwining integral depends on the parameter difference

An induced section is determined by its restriction to the maximal compact
subgroup. Its value at a general point follows by Iwasawa decomposition and
parabolic covariance. The section transported by `extendParameter` has the
same compact restriction. Injectivity proves that this transport and its
reverse form a linear equivalence, `extendParameterEquiv`.

The embedded inducing actions agree on the intersection of the Levi with the
maximal compact subgroup, since each diagonal block has determinant norm
one there. Thus a smooth functional for either parameter also defines a
smooth functional for the other. The intersection of its original open
stabilizer with the open compact subgroup in the Levi fixes that functional.

Let \(j.\mathrm{val}=i.\mathrm{val}+1\), and let the complex parameters
\(s,t\) satisfy \(t_i-t_j=s_i-s_j\). Fix one measure on the Borel sets of the
field. Suppose \(A_s\) and \(A_t\) each satisfy `IsIntertwiningIntegral` for
that measure at their respective parameters. For every section \(f\) at \(s\),
`compactRestriction_adjacent_integral_eq` equates the compact restrictions of
\(A_s f\) and \(A_t(\mathtt{extendParameter}\ f\ t)\).

`compactRestriction_adjacent_integral_eq` compares representing vectors for
the weak integrals at \(w^{-1}k\). Smooth dual separation reduces equality to
the scalar integrals of the same functional. The inversion coordinate map is
continuous because the entries of the radical matrix are coordinate projections
or constants and its inverse is the adjugate. This gives measurability for the Borel
structures. Pulling integration back through `inversionQuotientPoint`
identifies the two scalar functions by
`inducedEval_extendParameter_adjacent_integral`. The integrated section in
each case is evaluated at \(w^{-1}nk\). Applying the tensor reindexing shows
the desired equality on the compact chart.
