# Evaluation of rational Betti sections on a preconnected open

`Langlands.Shimura.PEL.HarrisTaylorCMBettiRationalEvaluation` studies the rational
Betti sections `cmHarrisLocalSections D C ρ U O` over an open `O` of
`Sh_U(ℂ) = G(ℚ) \ (X × G(𝔸_f)) / U`. These are the locally constant
`G(ℚ)`-equivariant functions on the preimage of `O` in `X × G(𝔸_f)` with values
in the representation `W`. The module compares them with the integral Betti
sections `cmHarrisIntegralBettiLocalSections`, which take values in
`B ⊗_K W` (where `B = K ⊗_ℚ ℚ_p`) and lie in the transported Harris lattice at
every point.

## Main declarations

- `cmHarrisComplexPreimage_predicate_eq O P hP hInv`: over a preconnected open,
  a locally constant predicate on the preimage that is invariant under the
  relation defining the quotient takes the same value at any two points.
- `cmHarrisRationalBettiEvaluation O x`: evaluation of rational sections at a
  point `x` of the preimage, as a `K`-linear map to `W`.
- `cmHarrisRationalBettiEvaluation_injective O x`: over a preconnected open,
  evaluation at one point is injective.
- `cmHarrisRationalBettiInclusion`: the `K`-linear map `w ↦ 1 ⊗ w` from `W` to
  `B ⊗_K W`.
- `cmHarrisRationalBettiEvaluationEquiv O x hI`: over a preconnected open, if
  evaluation of integral sections at `x` is surjective onto the transported
  lattice, then rational evaluation at `x` is a linear equivalence;
  `cmHarrisRationalBettiEvaluationEquiv_apply` computes it.

## Proof

The quotient map from the preimage of `O` to `O` is a quotient map of
topological spaces. A locally constant invariant predicate therefore descends to
a locally constant predicate on `O`, which is constant because `O` is
preconnected. Applied to the zero locus of a section, this gives injectivity of
evaluation.

The inclusion `w ↦ 1 ⊗ w` commutes with the action of the rational similitudes,
so the locus where an integral section takes values in the image of `W` is again
invariant and locally constant. If an integral section takes a rational value at
one point of a preconnected open, it therefore takes rational values everywhere
and defines a rational section. For surjectivity, a power of the coefficient
prime `ℓ` moves a given vector of `W` into the transported lattice. By
hypothesis an integral section takes that value at `x`, and dividing the
resulting rational section by the same power gives a rational section with the
given value.

## Sources

- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), §1, printed p. 655: a representation of `G` over a
  number field (absolutely irreducible there) gives a local system of vector spaces on the
  complex points of the Shimura variety. The Library models this local system by the rational
  Betti sections `cmHarrisLocalSections` of
  `Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology`, as `G(ℚ)`-equivariant locally constant
  functions on the preimage in `X × G(𝔸_f)`; the double quotient is that of Harris and Taylor,
  *The geometry and cohomology of some simple Shimura varieties*, §III.1, printed p. 92.
- Harris and Taylor, §III.2, printed pp. 94–96, construct lisse étale coefficient sheaves from
  a lattice stable under the level and apply the construction to the Harris level tower. The
  integral sections `cmHarrisIntegralBettiLocalSections` of
  `Langlands.Shimura.PEL.HarrisTaylorCMBettiLattice` take values in this lattice, transported
  to the Betti frame.

The results of this module are derived from these equivariant-function definitions; they are
not stated in the cited sources.
