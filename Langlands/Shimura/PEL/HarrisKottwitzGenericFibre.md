# Generic-fibre comparison at the hyperspecial lattice stabilizer

`GenericFibreComparisonStatement` states an isomorphism of presheaves on
componentwise admissible, locally Noetherian schemes over the Harris CM
field `K`. Each side is a presheaf valued in functors on the actual tame
compact-open transporter category. The isomorphism is natural both in
base change and in all level inclusions and tame Hecke arrows.

On the integral side, `WithAwayLevel.classTowerPresheaf` takes the
product of prime-to-p leveled class sets over the actual open connected
components. Each factor uses a level-preserving prime-to-p isomorphism
with its own polarization multiplier. The rational side likewise takes
the product of the connected rational class sets. Both presheaves pull
back each factor along the actual restricted scheme morphism to its
image component.

The integral presheaf is evaluated over `𝒪_K ⊗ ℤ_(p)` through its specified
map to `K`. For a test scheme with structure map `s` to `Spec K`, the
normalized rational presheaf is evaluated at `s ≫ cmConjugationBaseMap E K`.
This is the pullback of that presheaf along the base automorphism induced by
complex conjugation of `K`. The transport acts on the structure map and uses
the same underlying schemes and scheme morphisms. Admissibility is a
property of the underlying open connected component schemes, so this
involutive transport applies to the whole test category.

The normalized rational scalar map `harrisTaylorReflexToCM` is CM
conjugation composed with `harrisReflexToCM`. The extra conjugation in the
base map cancels it, as `harrisTaylorReflexStructure_cmConjugation` proves.
Kottwitz's prescribed reflex inclusion therefore gives the same
coefficients as the normalized Harris–Taylor convention at the transported
base. `genericSectionDeterminant` uses `HarrisKottwitzPrimeLocalDatum.determinant_map`
to express the integral reference determinant on sections of every open,
and `genericSectionDeterminant_eq_rational` identifies it with the
transported rational reference determinant on the full order basis.

`PrimeLocalHyperspecialLevel` supplies the compact open `K_p` of the
actual local Harris group at the place of `ℚ` above `p`, its hyperspecial
condition, and the equality of its subgroup with the right-multiplication
stabilizer of the datum's self-dual lattice. The datum includes the order
that acts on the lattice and the maximality of its completed order. The
canonical comparison of the completion with `ℚ_p` puts the local points
in the tensor algebra acting on this lattice. These data fix the first
factor of every product level. `productLevelFunctor` takes `U` to the
product level in the opposite Harris group and sends a tame operator
`g` to `(1, g)` via the adelic splitting. For `U` the opposite of the
ordinary compact open `K^p`, the full level is the opposite of
`K_p × K^p`. The frame convention is precomposition with the right
operator, as in the actual rational Harris presheaf.

The right side uses the full `disconnectedClassTowerPresheaf` at the
conjugated base and at these product levels. It evaluates on each connected
component using all rational Harris quadruple classes satisfying the
specified data.

Kottwitz, *Points on some Shimura varieties over finite fields*, §§5–6,
printed pp. 390–393, gives the integral moduli problem and its level maps.
In §8, printed pp. 399–400, the rational skew-Hermitian Betti homology
types yield the canonical copies of the generic fibre, with their number
in Case A given by `|ker¹(ℚ,G)|` and with one copy under the Hasse
principle. Harris–Taylor, *The Geometry and Cohomology of Some Simple
Shimura Varieties*, §III.1, printed pp. 90–93, defines the full rational
presheaf and describes these copies and the right translation of the
frames. Printed p. 94 gives the component product for the prime-to-p
isogeny version. Using the full rational presheaf includes every
canonical copy, and the choice of copy may vary by connected component.
