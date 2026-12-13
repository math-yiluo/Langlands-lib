# Extending a prescribed local cover to all ranks

`Langlands.KazhdanPatterson.KPSplitSteinbergDatum hn hA H c r` packages the
rank `r` inputs used to define an induced product of genuine representations.
Here `F` is a nonarchimedean local field, `n` is nonzero in `F`, `hA` states
that every coefficient in `μ_n(F)` has `n`-th power one, `H` is a
bimultiplicative pairing with these coefficients and `c` is an integer.
The fields are centrality of the kernel of the type A Steinberg projection,
a kernel homomorphism `ψ`, the equation sending each root defect to
`H⁻¹ x y`, and local splitting data for the parameter-zero cocycle multiplied
by the determinant twist with parameter `c`.

The definition groups the rank-dependent inputs of `IsKPInducedProduct`
and `KPInducedProductLiftStatement` so that replacing them together avoids
transporting a splitting between different cocycles. The construction below
requires the Steinberg relation for `H`. It applies in particular to the
inverse arithmetic Hilbert pairing used at a finite place.

## Existence and preservation of one rank

`exists_kpKernelCharacter_allRanks` works over an infinite field and with an
arbitrary commutative coefficient group. At rank zero there are no roots,
so conjugation is the identity by agreement on generators and the trivial
homomorphism suffices. For rank at least two `kpMilnorKernel` gives centrality
and `exists_typeASteinbergKernelHom` realizes `inverseMilnorSymbol H hH`.

At rank one `typeARankOneMatsumotoKernel` gives centrality and identifies the
kernel with symplectic Steinberg K₂. `symplecticKernelCoefficient_simpleDefect`
computes the coefficient on the simple root. For the other root, the torus
word at `a` is the inverse of the simple torus word at `a`. Hence its defect
at `(a,b)` is the inverse of the simple defect at `(b,a)`, using centrality
to move the defect past the torus word at `ab`. Skew symmetry of the inverse
Milnor symbol then gives the same prescribed value at `(a,b)`.

`KPSplitSteinbergDatum.nonempty` applies `exists_integral_localSplitData`
and rewrites the cocycle by `steinbergKPCocycle_eq_twist_zero`.
`KPSplitSteinbergDatum.exists_family` chooses data in each rank and updates
the family at the prescribed rank. Its value there equals the supplied datum,
including the splitting. This argument imposes no uniqueness requirement on
splittings or coefficient maps.
