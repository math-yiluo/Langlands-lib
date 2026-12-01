# Isometry of intertwining operators at imaginary points of holomorphy

`Langlands.Global.intertwiningImaginaryIsometry` proves
`IntertwiningImaginaryIsometryStatement` for number fields `F : Type`. At any
imaginary parameter in the holomorphy domain of the supplied alternate finite
expansion, the Gram sum of that expansion equals the induced inner product of
the corresponding input forms.

## Continued adjunction

`intertwiningContinuedAdjunction` proves `IntertwiningContinuedAdjunctionStatement`
by applying `intertwiningContinuedAdjunction_of_inputs` to
`intertwiningConvergentAdjunction` and `intertwiningReflectedRegionAgreement.{0}`.
The first theorem gives the adjunction of the intertwining integrals on a
regular region in the forward parameter. The second identifies the reverse
continuation at \(\nu=-w\bar\lambda\) with the reverse integral on that region
where the reverse coefficients are holomorphic.

The reduction uses the integral identity there to compare two scalar
meromorphic functions in the source chart. For the reverse pairing, the
coefficient vectors giving integrable pairings form a subspace, and the
conjugate-linear pairing on it extends to the full coefficient space by a
projection. The identity theorem then gives adjunction wherever both expansions
are holomorphic and the reverse pairing has an integrable integrand.
[Adjunction reduction](AdelicIntertwiningAdjunctionReduction.md)

## Isometry

The isometry proof is the application of `intertwiningImaginaryIsometry_of_inputs`
to `intertwiningContinuedAdjunction`, `intertwiningCocycle.{0}` and
`intertwiningMeromorphicContinuation.{0}`, in that order. Universe `0` in the
last two arguments matches the number-field universe of the target.

The reduction uses meromorphic continuation to obtain finite expansions of the
inverse operator on the target forms. The cocycle relation, specialized to \(w\)
and \(w^{-1}\), and `IsIwasawaCompact.intertwiningOperator_one_self` identify the
composite expansion with the input form on the common domain.

Write \(f_j(\lambda)\) for the alternate expansion of \(M(w,\lambda)v_j\)
and `λ_s = realChart e s` for the parameter of \(s\). The proof considers
the Gram function \((f_j(\lambda_s),f_{j'}(\lambda_{-\bar s}))_{P'}\).
Square integrability gives integrability of the pairwise integrands, and
`inducedInnerProduct_sum_sum` expresses this pairing as a finite sum. On a
common open dense set the alternate and original expansions agree at both
parameters. The cocycle computation identifies the inverse operator applied
to the second expansion with \(v_{j'}\). Thus the right integrand in the
adjunction is integrable by square integrability of \(v_j\) and \(v_{j'}\).
Continued adjunction gives the constant value \((v_j,v_{j'})_P\) for the
Gram function on this set.

The chart point \(s_0\) of the given imaginary parameter is fixed by
\(s\mapsto-\bar s\). The alternate coefficients are holomorphic at the given
parameter, so the Gram function is continuous at \(s_0\).
`eq_of_continuousAt_of_dense` gives the same value at \(s_0\), where the two
parameter arguments coincide and the sum is the one in the statement.
[Isometry reduction](AdelicIntertwiningImaginaryIsometryReduction.md)

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein
  series* (1995), IV.3.12, p. 161, combines adjunction and the functional
  equation to obtain the norm identity for cuspidal data in relative rank
  one at imaginary points of holomorphy. The Lean reduction uses the same
  identities with two input forms in the square-integrable induced spaces
  and specializes the resulting pairing by continuity. The registered source
  `moeglin-waldspurger-1995-spectral-decomposition`, chapter file
  `08.3_pp_149_164_The_case_of_relative_rank_1.pdf`, has SHA-256
  `da75f343feb022346c42011c7d1db12f2519aa146e2180809e7275332abe2def`.
  VI.2.3, p. 264, discusses unitarity on the imaginary axis for discrete
  Levi data, in `9.4.2_pp_259_272_Spectral_decomposition.pdf` (SHA-256
  `aeed96df43d7724c109e2bd8a977c3f85798c5a10ba5903d860c4e0703206c1c`).
- The integral adjunction and the reflected convergence cone come from
  Mœglin–Waldspurger II.1.8 and II.1.6(iv), in
  `06.1_pp_78_100_Definitions.pdf` (SHA-256
  `948dbfd356c2f068c1dc793a52e4c700334eb5236b740f1c775da535b747111c`).
  IV.1.9(e), p. 140, continues the adjunction meromorphically, in
  `08.1_pp_135_141_The_results.pdf` (SHA-256
  `d5a1e6a9528b0dd89e6b852378030296ca469f6102bbf8282c8e2f1b4f7e1137`).
  Both files belong to the same registered source.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein
  series* (2024), Theorem 2.3(3) and (5), p. 191, give the finite-dimensional
  meromorphic continuation and cocycle relation used by the isometry reduction.
  The registered journal PDF `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`
  has SHA-256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
