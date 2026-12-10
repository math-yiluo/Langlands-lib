# Precomposition by an automorphism of a field-valued point

Let \(s\colon \operatorname{Spec}\Omega\to S\) be a field-valued point and
let \(g\) be an automorphism of \(\operatorname{Spec}\Omega\) over \(s\).
`pointPrecompositionAut` gives the loop at \(s\) that sends each lift \(x\)
of \(s\) to \(g\mathbin{\gg}x\). It applies `fiberFunctorPointIso` to
the inverse of the isomorphism of points induced by \(g\). The path
construction takes the inverse isomorphism when it acts on lifts.

`fiberFunctorPointIso_eq_pointPrecompositionAut` identifies any such
path with this loop when its inverse has underlying map \(g\).
The proof uses extensionality on the lifts of each cover.
`fieldIdentityPrecompositionIso` supplies the point isomorphism from the
identity field point to its composite with \(g\), again with underlying
inverse \(g\).
