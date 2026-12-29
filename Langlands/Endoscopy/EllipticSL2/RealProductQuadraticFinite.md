# A comparison using only the finite components

Let \(L=K(\sqrt d)\) be a quadratic field extension of a number field.
For a Hecke character \(\xi\) of \(L\), `quadraticFinite d ξ x v` evaluates
its finite component at \(v\) on the coordinate of the principal idele of
\(x\in L^\times\). Write \(C_f(x)\) for the product over all finite places.

`quadraticFinite_eq_one` evaluates an unramified component at an integral
unit using `integralUnitAt`. Hence `quadraticFinite_prod` computes \(C_f(x)\)
over any finite set containing all ramified places of the character and
all places where \(x\) or its inverse is nonintegral. Such a set exists by
`exists_finset_isUnramifiedAt` and `nonunitPlaces`. Adding the integral
control set of the character allows `diagonal_multiplicative_product` to
give `quadraticFinite_full_product`, the product formula with every
archimedean factor included.

## Totally real base

Now assume \(K\) totally real, \(d\) negative at every real place, and
the selected places indexed by \(I\) enumerate all real places without
repetition. `quadraticPlace_isComplex` and `quadraticPlace_injective` give
at least \([K:\mathbb Q]\) complex places of \(L\). Since the degree of
\(L\) is twice this number, the signature formula forces equality and
excludes real places. `quadraticCM` follows by `IsCMField.ofCMExtension`
and `quadraticPlace_bijective` by counting. Reindexing the infinite product
in the product formula proves `quadraticComplement_eq_finite` for every
Hecke character and every principal idele.

`exists_quadraticFinite_comparison` combines this equality with the
construction in `RealProductQuadraticCM`. For a finite enumeration and
arbitrary \(m_i\in\mathbb Z\) there is one \(\xi\) with oriented components
\(\xi_i(z)=(z/|z|)^{2m_i-1}\). For every \(x\in L^\times\) it satisfies

\[
C_f(x)^2=\prod_i(\xi_i|_{T_i})^{-1}(h_i(x)),\qquad
C_f(x)\,\mathrm{character}((\xi_i)_i,\mathrm{principalPairs}(x))=1.
\]

Here \(h_i(x)\) is the real projection of the Hilbert image, \(T_i\)
is the local norm-one torus and `character` is the product of the
auxiliary comparison characters on the indicated principal pairs. The
two equations follow from `QuadraticWeightRealization.square` and
`quadratic_product`. They concern principal ideles and retain all finite
components that can contribute.
