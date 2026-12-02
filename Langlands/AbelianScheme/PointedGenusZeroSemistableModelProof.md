# The projective-line model of a pointed genus-zero curve

`Langlands.AbelianScheme.pointedGenusZeroSemistableModel` proves
`Langlands.AbelianScheme.PointedGenusZeroSemistableModelStatement`. The model
is \(\mathbf P^1_R\), where \(R\) is the given discrete valuation ring and
\(K\) is its fraction field.

## Identifying the generic fibre

Smoothness and geometric connectedness give geometric integrality, so
properness gives \(H^0(C,\mathcal O_C)=K\).
`Scheme.genus_eq_arithmeticGenus` gives arithmetic genus zero. The rational
point \(p\) given by `s` has invertible ideal sheaf `s.ker`, whose dual is the line bundle
\(L=\mathcal O_C(p)\) of degree one. The degree calculation uses the fact
that the closed subscheme defined by the ideal has a one-dimensional space
of global functions over \(K\).

`Scheme.finrankH_zero_eq` gives \(\dim_K H^0(C,L)=2\). The arithmetic genus
and degree are preserved by extension to an algebraic closure, where
`Scheme.isVeryAmple_of_degree` applies since \(1=2g+1\).
`IsVeryAmple.of_pullback` descends very ampleness to \(K\).

The proof chooses a basis of \(H^0(C,L)\) and expresses the coordinate
sections of a very ample embedding in this basis. If a coordinate section
generates \(L\) at a point, at least one basis section generates there.
In a local trivialization this follows because the coefficient of the
coordinate section is a linear combination of the basis coefficients.
The basis sections therefore define a morphism \(C\to\mathbf P^1_K\).
`ProjectiveSpace.mono_of_eq_sum_smul` makes it a monomorphism using the
same linear combinations. The morphism is proper and locally of finite
type, hence finite by local quasi-finiteness of finite-type monomorphisms.
Finiteness and monicity give a closed immersion.

The generic point of the integral curve \(C\) is nonclosed since the curve
has dimension one. A closed immersion preserves this nonclosedness.
The integral projective line has dimension at most one, so this image
point is its generic point. The closed image is thus the whole target,
and the surjective closed immersion is an isomorphism over \(K\).

## Verifying the model

The structure morphism of \(\mathbf P^1_R\) is proper and smooth of
relative dimension one, hence flat. Base change identifies each geometric
fibre with a projective line over the algebraic closure of the residue
field. This gives connectedness. Smoothness over that field gives
reducedness, dimension one and formal smoothness of each stalk map.
These supply the geometric-fibre conditions of `IsSemistableCurve`.

The two affine charts of \(\mathbf P^1_R\) are spectra of a polynomial
ring in one variable over \(R\). A discrete valuation ring is a principal
ideal domain, so its polynomial ring is a unique factorization domain and
therefore integrally closed. `spec_hasNormalStalks` gives normal stalks
on the charts, and the open immersions identify them with the model's
stalks. Finally `ProjectiveSpace.isPullback_map` identifies the base change
along \(\operatorname{Spec}K\to\operatorname{Spec}R\) with \(\mathbf P^1_K\).
Transporting this pullback along \(C\simeq\mathbf P^1_K\) gives the required
pullback square.

## Sources

The model comes from the pointed paragraph of the Stacks Project,
*Semistable Reduction*, Section 15, printed p. 55. The registered
chapter is `stacks-project-ed88ff78-semistable-reduction` (version ed88ff78).
[Tag 0CDK](https://stacks.math.columbia.edu/tag/0CDK)

The degree-one line bundle and its complete linear system implement
condition (6) implying (1) in the Stacks Project, *Algebraic Curves*,
Proposition 10.4, printed pp. 20–21, via Lemma 10.2, printed pp. 19–20.
The Lean proof obtains the dimension and very ampleness of the linear
system by the Riemann–Roch and very ampleness results described above.
The registered chapter is `stacks-project-ed88ff78-algebraic-curves`
(version ed88ff78).
[Tag 0C6U](https://stacks.math.columbia.edu/tag/0C6U),
[tag 0C6T](https://stacks.math.columbia.edu/tag/0C6T)
