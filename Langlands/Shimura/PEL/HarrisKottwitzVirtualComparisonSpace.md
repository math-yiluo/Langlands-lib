# The space of comparisons with prescribed descent

`VirtualWitt.Comparison` isolates the operators needed for the unpolarized
comparison in a virtual frame. The source `V` is over `J`, the target dual is
over `L`, and the two scalar Frobenius automorphisms agree on `J`. The
source operator is `Φ`, the target operator is `F`, and `π` is the rational
endomorphism. The space consists of `J`-linear maps `η` into the `L`-dual of
`S` which intertwine the indicated actions and satisfy

\[
  \eta(\Phi^r x)(\pi z)=\eta(x)(z).
\]

The inverse-semilinear operator sends `η` to the comparison whose value on
`x,z` is `σ⁻¹(η(Φ x)(F z))`. Commutation preserves the defining constraints.
The operator is injective by surjectivity of both Frobenius operators. In
finite dimensions it is surjective by equality of the semilinear ranks of
the domain and image. Its `r`-th iterate evaluated on `x,π z` equals
`σ⁻ʳ(η(x)(Fʳ z))`.

`exists_frame` assumes that fixed comparisons span this space and that some
comparison becomes bijective over `L`. The determinant argument in
`exists_fixed_bijective` gives such a comparison that is fixed. Faithful
flatness gives injectivity over `J`, the image spans over `L`, and fixedness
is precisely the Frobenius equation. No condition on the polarization is
included here.
