# Section cochains on the points of a split torus

Let \(L/F\) be a finite Galois splitting field of a torus \(S\) in a
Galois extension \(K/F\). Write \(p\) for restriction, \(j\) for extension
of cocharacters, and \(G=\operatorname{Gal}(L/F)\). The map `eval`
evaluates tensors of units and cocharacters over \(L\) and then extends
the points to \(K\). It intertwines the two Galois actions and identifies
the tensor module with the points fixed by the kernel of \(p\).
For pure tensors it evaluates the extended cocharacter at the extended
unit, by compatibility of the two constructions of scalar extension.

Given a finite two-cocycle \(a\) in units, `standard` evaluates the
tensor cochain of `KottwitzFinite`. For a cocharacter \(y\) its value at
\(g\in G\) is the product over \(h\in G\) of the evaluations of
\(j(ghy)\) at \(a(g,h)\) viewed in \(K\). Write this cochain as \(b_y\).
Its differential after inflation is the evaluation of \(j(Ny)\) on
\(a(p\sigma,p\tau)\), where \(N\) is the group norm.

For a normalized representative of a Tate class, `section_surj`
classifies locally constant cochains on the larger group whose
differential is the evaluation of \(j(m)\) on that same factor set,
with \(m\) invariant. Split Hilbert 90 and `KottwitzDescent.descend`
reduce the cochain up to a coboundary to a finite tensor cochain.
`KottwitzFinite.section_surj` gives \(y\) with \(Ny=m\), and evaluation
of its finite trivializing tensor supplies the remaining coboundary.
Thus the original cochain differs from the inflation of \(b_y\) by
a coboundary. Finally `principal_iff` combines descent of a trivialization
with the finite calculation to characterize vanishing in coinvariants
by \(Ny=0\) and principality of the inflated \(b_y\).
