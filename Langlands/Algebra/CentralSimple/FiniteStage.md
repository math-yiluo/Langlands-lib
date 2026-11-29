# Finite stages of central simple algebras

`Langlands.CentralSimple.FiniteStageStatement` says that for an algebraic field
extension \(K/k\), a finite central simple \(K\)-algebra \(A\), and a finite
set of elements of \(K\), there is a finite intermediate field \(F/k\)
containing those elements and a central simple \(F\)-algebra \(B\) with
\(K\otimes_F B\simeq A\) as \(K\)-algebras. `finiteStage` proves the statement
in every universe. `exists_finite_stage` is its pointwise form.

Take a finite \(K\)-basis of \(A\) and adjoin to \(k\) the coefficients of
its pairwise products, the coefficients of the identity, and the prescribed
scalars. These elements are algebraic over \(k\), so the resulting field \(F\)
is finite over \(k\). The vectors with coordinates in \(F\) form an
\(F\)-subalgebra \(B\) of \(A\), with the original basis vectors as an
\(F\)-basis. The scalar extension map takes the resulting \(K\)-basis of
\(K\otimes_F B\) to the chosen basis of \(A\), which makes it an algebra
equivalence.

The two-sided multiplication map \(B\otimes_F B^{\mathrm{op}}\to
\operatorname{End}_F(B)\) is injective. In the tensor basis, a relation
annihilating the basis of \(B\) gives the same relation on the basis of \(A\)
after extending its coefficients to \(K\). The enveloping equivalence
`envelopingEquiv` for \(A\) forces all of its coefficients to vanish. The source
and target have equal finite dimension, so injectivity gives surjectivity.
The results `isSimpleRing_of_enveloping_surjective` and
`isCentral_of_enveloping_surjective` give simplicity and centrality of \(B\).
This is the structure-constant argument for finite descent, with the
central-simple condition verified using the enveloping map.
