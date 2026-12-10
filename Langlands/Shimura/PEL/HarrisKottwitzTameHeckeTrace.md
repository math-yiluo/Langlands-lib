# The tame Lefschetz number as a Hecke trace

`cmHarrisTameHeckeAdelicElement` is the ordinary finite-adelic element of the
product transporter on a normal tame refinement. It uses the inverse-unop
convention of `smallCMArrowElement`.

`cmHarrisTameHeckeLefschetzNumber_eq_heckeGaloisTrace` rewrites the normalized
Lefschetz number as the alternating trace of this double coset composed with
the conjugate-place Frobenius power on the fixed vectors of the tower.

In each degree, `cmHarrisLambdaNormalTrace_comp_transporter` replaces the
index-divided normal trace and pullback by `levelHeckeOperator`. The
refinement inclusion required by that identity is the inclusion in the
product Hecke intersection. The fixed-vector comparison follows from
`cmHarrisLambdaNormalInvariants`.

`cmHarrisLambdaTowerExtendScalarsFixedVectorsIso` identifies the level
cohomology after self-extension of scalars with the fixed vectors of the
scalar-extended tower. This isomorphism intertwines the Galois action.
Its underlying map is the scalar extension of the level leg followed by
the fixed-vector scalar extension. The Hecke intertwining follows from
`towerFixedLegEquiv_levelHeckeOperator` and
`fixedVectorsBaseChangeEquiv_heckeOperator`. Trace invariance under
conjugacy and `trace_baseChange_of_field` give equality of traces.
Distributing the inverse index through the alternating sum gives the
stated Lefschetz number.
