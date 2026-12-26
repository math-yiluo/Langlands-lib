# Separating cuspidal values by orbit sums

`cuspidalSections` proves `CuspidalSectionsStatement`. The proof uses
only the structures `Rows.Quotients` and `Rows.CuspidalChart` of
`CuspidalSections` and the notions `Rows.CuspidalImage` and
`Rows.Separates` of `LocalCuspidal`; no other result is invoked.

## Disjoint finite sets

The private lemma `separateSums` gives the first conjunct. For disjoint
finite sets \(C,D\) with \(C\) nonempty, choose \(a\in C\). For each
other point \(b\) of their union take an algebra element separating
\(a\) and \(b\) and subtract its value at \(b\) (a constant, hence in
the subalgebra). The product of these differences belongs to the
algebra, is nonzero at \(a\) and vanishes at every other point of
\(C\cup D\). Its sum on \(C\) is its value at \(a\), whereas its sum on
\(D\) vanishes, since \(a\notin D\). This also works when the product
is empty: then \(C=\{a\}\), \(D=\varnothing\) and the product is the
constant \(1\).

## Bounded compatible realizations

Fix an orbit \(o\) and a chart for it. For a function \(\varphi\) in the
chart's space take the ordinary classes \(q_m\) provided by `extend`.
Their stable values lie in the compatible subspace, hence by `image`
come from one source test \(f\). Choose, by `representatives`,
representatives \(g_m\) of the classes with the stated common bound.
Stable evaluation factors through each class (`stable_eq`), so the
transfer of \(f\) at each \(m\) equals the stable evaluation of
\(g_m\), and the \(g_m\) together with \(f\) form a compatible family
contained in the bound. The two trace factorizations (`reference_eq`,
`occurrence_eq`) give the prescribed values of \(\varphi\) on its
reference coordinate over \(M = o.1\) and at all occurrences.

This constructs a `CuspidalImage` over \(M\) with the chart's bound,
function space and support condition.

## Separation

Write \(C_s\) for the finite twist fibre `fibre s` of an orbit \(s\).
Keep the chart's function `seed`, which lies in the space and is
nonzero at \(o\). For each other orbit \(t\) over \(M\) at which it is
nonzero, \(C_o\) and \(C_t\) are disjoint and \(C_o\) is nonempty, so the first part gives an algebra element \(f\)
whose sums over the two fibres differ. The multiplier
\(\mu(s)=\sum_{p\in C_s} f(p)\) then has \(\mu(t)\neq\mu(o)\), and by
`multiply` multiplication by \(\mu\) preserves the chart's space. This
is `Rows.Separates`.
