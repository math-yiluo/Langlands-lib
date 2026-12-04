# Local invariants of the reflected Tate twist

Module `Langlands.Correspondence.Laumon.LocalFourierReflectionTateInvariance`. It states
`LocalFourierReflectionTateInvarianceStatement` and does not prove it.

Let `k` be a finite field and `ℓ` a prime different from its characteristic. For an end `e`,
`localFourierReflectionTateFunctor ℓ e` (module `LocalFourierInverse`) is Laumon's correction
\(W \mapsto a^*W(1)\) on arithmetic lisse sheaves on the punctured end: pullback along the
coordinate reflection `puncturedEndReflection k e` (the automorphism \(t \mapsto -t\) of
`endField k`), followed by `fieldLisseTensor` with the Tate line `localFourierEndTateLine ℓ e`.
In Laumon's Théorème (2.4.3)(i) c), \(\mathcal F^{(0,\infty')}\) is an equivalence from the
lisse sheaves at the origin onto those at the dual infinity with slopes in \([0,1[\); its
quasi-inverse takes a sheaf of that subcategory back to the origin by the exchanged transform
\(\mathcal F^{(\infty',0)}\) followed by this correction at the origin.
[Laumon 1987, (2.4.3)(i) c), p. 163](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Statement

`LocalFourierReflectionTateInvarianceStatement`: for every finite field `k`, prime `ℓ` with
`ringChar k ≠ ℓ` and end `e`,

1. `localFourierReflectionTateFunctor ℓ e` is full and faithful;
2. for every lisse sheaf `W`, the monodromy of \(a^*W(1)\) has the rank of the monodromy of `W`;
3. for every `W` and every real `μ`, after restriction along `completionRestriction k` to the
   absolute Galois group of `LaurentSeries k`, the slope-`μ` summands (`slopeSummand`) of the
   monodromies of \(a^*W(1)\) and of `W` have the same dimension.

By 3, \(a^*W(1)\) and `W` have the same slopes and, since the Swan conductor `ladicSwan` is
\(\sum_\mu \mu \dim V_\mu\), the same Swan conductor.

## Mathematical origin

The statement is a derived input, independent of the Fourier transforms. The correction occurs
in the quasi-inverse of (2.4.3)(i) c) and in the composition isomorphisms of (2.5.6). Laumon's
(2.5.5) computes the rank and Swan conductor of \(\mathcal F^{(0,\infty')}(V)\) by stationary
phase and the Grothendieck–Ogg–Shafarevich formula. The derived argument for the inclusion of the
image of \(\mathcal F^{(0,\infty')}\) in the slopes \(<1\), recorded in the companion source
map, §3, uses the invariance of rank and Swan conductor under the correction to transport these
formulas along the composition isomorphisms of (2.5.6). This module states that invariance,
together with full faithfulness of the correction, for an arbitrary lisse sheaf.
Valuation-preserving transport and the unramified, tensor-invertible Tate line give it, as
follows.
[Laumon 1987, (2.5.5)–(2.5.6), pp. 167–169](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
[Companion source map, §3](../../../notes/henniart/laumon-local-fourier-source-map.md)

- The reflection `a` is an automorphism of `Spec (endField k)` over `Spec k`, an involution, so
  \(a^*\) is an equivalence of lisse sheaves. On monodromy it is transport of structure along an
  extension of `a` to the separable closure. On the completion, `a` extends to the automorphism
  \(t \mapsto -t\) of `LaurentSeries k`, which preserves the valuation and therefore the upper
  ramification groups (Serre, *Local Fields*, IV §3), hence the slope summands; in the Library,
  `slopeSummand_comp_semilinear` of the module `SlopeInvariance` is this transport for slope
  summands.
- The Tate line \(\overline{\mathbf Q}_\ell(1)\) is lisse of rank one and its monodromy factors
  through the Galois group of the constants, so inertia acts trivially on it. Tensoring with it is
  an equivalence (its inverse is tensoring with \(\overline{\mathbf Q}_\ell(-1)\);
  `tateTwistTensorNegIso` of the module `ArithmeticTateTensorInverse` identifies their tensor
  product with the unit), it keeps the rank, and twisting by a character trivial on wild inertia
  keeps every slope summand (Laumon (2.1.2.4)–(2.1.2.5), p. 152; `slopeSummand_twist` of the module
  `SlopeInvariance`).

[Laumon 1987, (2.1.2.4)–(2.1.2.5), p. 152](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
