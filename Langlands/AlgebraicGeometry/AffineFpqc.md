# The affine fpqc site

`Langlands.AffineFpqc.coverage` uses finite families of affine tests over
a commutative ring \(k\). A family covers if its maps of schemes are
flat and jointly surjective. This is the finite affine basis for the
fpqc topology. The maps between affine schemes are quasi-compact.

The `spec` functor forgets the map to the base after applying `algSpec`.
The fibre product of affine schemes over an affine scheme is affine.
`exists_pullback` uses the essential image and fullness of `algSpec`
to realize it by an affine test over \(k\), retaining both projections.
This gives the pullback axiom for the coverage by stability of flat
covering families under base change.

`topology` is the generated Grothendieck topology. `presheaf` converts a
covariant functor of algebras into a presheaf on this site using the
double opposite equivalence. This supplies the site for the framed
torsor functors in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§3.1–3.3, on general affine tests.
