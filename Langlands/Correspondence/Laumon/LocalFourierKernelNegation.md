# The local Fourier kernels under simultaneous negation of both coordinates

Let `ν` be an automorphism of the end ring that fixes the constants `k` and
sends the uniformizer `t` to `−t`, and let `νF` be its extension to the end
field. Laumon (1987), (2.4.1), printed p. 162, gives the sheaves of the three
phases `(0,∞')`, `(∞,0')`, `(∞,∞')`, extended by zero to `T ×_k T'`, and
(2.4.2)–(2.4.2.3), printed pp. 162–163, define the local Fourier transforms from
them. The Library's local kernel of a phase is built from `Lψ(xx')` through the
coordinates of the phase, and `Lψ(xx')` is invariant under
`(x, x') ↦ (−x, −x')`. This module shows that the pullback of
each local kernel along `ν × ν` (`localFourierProductMap`) is naturally
isomorphic to the local kernel of the pullback of the input along `Spec νF`.
This is the first clause of `LocalFourierReflectionStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierBaseChange`).

## Negation on the line and on the plane

- `polynomialNeg` is the substitution `X ↦ −X` of `k[X]`.
  `specMap_comp_isoSpecPolynomial_inv_comp_neg`: a point `X = φ(X)` of the
  affine line followed by the negation is the point `X = −φ(X)`. It is stated
  over an arbitrary commutative ring.
- `specMap_comp_endTraitToChart` and `specMap_comp_puncturedEndToLine`: the
  chart map of an end trait, and the map of a punctured end to the line,
  intertwine `Spec ν` (resp. `Spec νF`) with the negation of the line. The
  coordinate is `t` or `1/t`, and `(−t)^{±1} = −t^{±1}`.
- `planeNeg` is the negation `(x, x') ↦ (−x, −x')` of the Fourier plane
  `A × A'`, typed at the fibre product of the two affine lines over `k`
  (`planeNeg_fst`, `planeNeg_snd`, `planeNeg_over`). It fixes the standard
  pairing `xx'` (`planeNeg_appTop_stdPairing`, `planeNeg_comp_pairing`).
- `comp_planeNeg_of_coordinates`: a map to the plane whose two coordinates are
  intertwined with the negation of the line is intertwined with `planeNeg`.

## Invariance of the kernel

`nonempty_arithmeticFourierKernel_planeNeg`: the pullback of `Lψ(xx')` along
`planeNeg` is isomorphic to `Lψ(xx')`. This is
`nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback` of the
WeilConjectures package, applied to `planeNeg` over `Spec k` and the standard
pairing, which `planeNeg` fixes.

## Lifts to the phases

`zeroInfinityNeg`, `infinityZeroNeg` and `infinityInfinityNeg` lift `ν × ν` to
the opens `T × η'`, `η × T'` and `η × η'` of the three phases. Each is a map of
fibre products, using `Spec νF` on the punctured factors
(`puncturedEndToTrait_comp_specMap`). `localFourierPhaseNeg` collects them,
and the following results describe it:

- `isIso_localFourierPhaseNeg`: it is an isomorphism when `ν` and `νF` are
  bijective;
- `localFourierPhaseNeg_inclusion`: it lies over `ν × ν`;
- `localFourierPhaseNeg_planeMap`: it intertwines the coordinates `U_φ → A × A'`
  of the phase with `planeNeg`.

## The natural identification

`nonempty_localFourierKernel_iso` is a general transport statement. Its data
are an automorphism `a` of the source trait `Spec(endRing k)` itself, an
automorphism `P` of `T ×_k T'` over `a` (`P ≫ pr = pr ≫ a` for the source
projection `pr`), an automorphism `b` of the punctured source trait over `a`,
and an automorphism
`G` of `U_φ` over `P`. The coordinates of the phase must intertwine `G` with an
endomorphism `N` of the plane that fixes `Lψ(xx')`. The local kernel is built
in four steps:

1. extension by zero from `η` to `T`,
2. pullback to `U_φ`,
3. tensor product with the pullback of `Lψ(xx')`,
4. extension by zero to `T ×_k T'`.

The identification combines four natural isomorphisms, one per step:

- base change of extension by zero along the cartesian squares of `G` and `b`
  (`CondensedRing.derivedOpenExtensionPullbackIso`);
- the composition isomorphisms of derived pullbacks;
- the monoidal structure of the derived pullback (`commTensorRight`);
- invariance of the pulled-back kernel under `G`.

`nonempty_localFourierKernel_negIso` applies this with `a = Spec ν`,
`P = ν × ν`, `b = Spec νF`, `G = localFourierPhaseNeg` and `N = planeNeg`.
