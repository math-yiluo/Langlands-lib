# Stable product sums over transferred classes

`heckeBlockProjection` proves
[HeckeBlockProjectionStatement](HeckeBlockProjection.md). Write
\(j=(d,i)\) for an index of the [tensor family](HeckeBlockComposite.md)
and \(T_j(f)\) for `H.value f d i`. The hypothesis `Total` gives a
single unconditionally convergent sum of the \(T_j(f)\) with value
\(L(f)\) for every symmetric test. For each ambient class \(c\) and
\(f\) in the spanning set \(B\), `Displays.fibre` gives

\[
  \sum_{j=(d,i)\, :\, q(d)=c} T_j(f)
     = \sum_{d\, :\, q(d)=c} W(f)(d).
\]

The left side is a `HasSum` over the subtype of all such pairs. The
right side is the grouped component `Y.component q W c` at \(f\).

## One symmetric test for all the columns

Fix \(f\in B\). Choose a level \(V\), a representative \(x\) of \(f\)
at that level, the tensor splittings \(p_j\), and a finite set \(S\) as
in `Displays`. The same \(S\) contains the supports of \(U_V(x)\) and
of **every** \(p_j(x)\), even when the index set is infinite. These
choices may vary with \(f\). Finiteness of each support separately
would give no common finite set on which to interpolate.

For a level label \(a\), put \(Q(a)=q([a])\). For \(a,b\in S\) with
\(Q(a)\ne Q(b)\), `Display.action` uses `Display.separate` and the
stable expansion's eigenrelation. Convolution by the chosen spherical
test preserves symmetry and multiplies all columns \(U_V,p_j\) by the
same transform \(w\), with \(w(a)\ne w(b)\). Constants act by scaling,
subtraction acts by taking differences of tests, and products act by
successive applications on symmetric level tests.

Let \(A=\{a\in S:Q(a)=c\}\). For fixed \(a\in A\), multiply the
functions \((w-w(b))/(w(a)-w(b))\) over \(b\in S\setminus A\), choosing
\(w\) for each pair. The product \(u_a\) is one at \(a\) and zero on
\(S\setminus A\). Hence \(1-\prod_{a\in A}(1-u_a)\) agrees with the
indicator of \(A\) on \(S\), including when \(A\) is empty. The values
of \(u_a\) at other members of \(A\) are immaterial. In particular,
source classes with the same image never need to be distinguished.

`project` realizes this multiplier by a single symmetric test \(g\).
No column acquires support outside its original support. Summing the
stable column at \(g\) gives \(L(g)\), which equals the grouped component
at \(f\) by the passage from level to global coefficients. For a tensor
column, `Display.label` puts its original support over \(q(d)\), so
`Display.split` gives \(T_j(g)=T_j(f)\) if \(q(d)=c\) and zero otherwise.
Applying `Total` at \(g\) and `hasSum_subtype_iff_indicator` proves the
formula directly, without summing first at individual source classes.

## Factorization and vanishing

Given `Pair` for every \((d,i)\) at \(q(d)\), `Displays.products` keeps
the same lower labels and tensor maps on the subtype above. Its defining
equality \(q(d)=c\) supplies `Pair` at \(c\). Under `Opposite` and
\(t\ge 0\), [Products.factors](HeckeBlockSources.md) uses `Pair.reads`
to obtain the required radius and finite polynomial identities. Linearity
and closure of `HasSum` under addition and scalar multiplication extend
the formula from \(B\) to all symmetric tests, giving `Factors`.

Finally, a nonzero grouped value on a symmetric test would give a product
source by `Factors.source`. With `R.Below N` and `P.Separates`, lower-degree
induction excludes such a source if no parameter has both radius \(t\)
and class \(c\). This is the vanishing asserted by `Products.vanish`.
