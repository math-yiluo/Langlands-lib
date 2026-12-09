# Tools for products of cuspidal lines: factorization, one-block factors, unitarity

Small facts used by the case analysis of the proof of `KPSegmentSingletonBaseStatement`.

- `SmoothRep.exists_factor_of_range_le`: a morphism \(f:A\to C\) whose range lies in the range of an
  injective morphism \(g:B\to C\) factors through \(g\); the factor is injective when \(f\) is.
- `exists_unitarizable_kpLineTwist`: an irreducible quasicuspidal genuine representation \(\rho\) has
  a real twist \(\rho\nu^s\) that is unitarizable, and then the central character of \(\rho\) has norm
  \(|\det|^{-s}\) (Kaplan, Lapid and Zou: every irreducible cuspidal representation is a twist of a
  unitarizable one by a real power of \(\nu\)).
- `uniform_one_eq_oneBlock`: the uniform shape with one block of size \(d\) is the one-block shape of
  rank \(1\cdot d\).
- `heq_const_rankCastRep`, `rankCastRep_uniformOne_tensor`: the uniform Jacquet module of the
  transport to rank \(1\cdot d\) of an irreducible \(z\) of rank \(d\) is a metaplectic tensor product
  of the one-term family \((z)\).
- `isKPWeaklyEquivalent_rankCastRep_of_uniformOne`: an irreducible \(x\) of rank \(1\cdot d\) whose
  uniform Jacquet module is a metaplectic tensor product of \((z)\) is weakly equivalent to the
  transport of \(z\).
- `IsKPInducedProduct.isSemisimpleRepresentation`: a product of admissible unitarizable factors is
  semisimple. The induction carries the invariant positive form `kpNormalizedInductionPositiveForm`,
  is admissible (`isAdmissible_kpNormalizedInduction`), and admissible unitarizable representations
  are semisimple (`admissibleUnitarySemisimplicity`).

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), §2–§4.
