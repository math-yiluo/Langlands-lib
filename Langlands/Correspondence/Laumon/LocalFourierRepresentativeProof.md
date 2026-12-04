# Global representatives of the local Fourier inputs

The module `Langlands.Correspondence.Laumon.LocalFourierRepresentativeProof`, namespace
`Langlands.Henniart.Laumon`, proves `LocalFourierRepresentativeStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierConcentrationReductionStatement`) as the theorem
`localFourierRepresentative`. This is the passage from local to global of Laumon (1987), (2.2.2),
printed pp. 156–157.

Let `k` be a finite field of characteristic different from `ℓ`, let `φ` be a phase and let `V` be
a lisse `ℓ`-adic sheaf on the punctured trait `η = Spec(endField k)`. The theorem provides a
bounded constructible complex `K` on the affine line `𝔸¹_k` whose Weil realization is perverse,
whose cohomology sheaves are lisse on `𝔾_m`, and which represents `V` at the source end of `φ`
(`LocalFourierRepresentative ℓ K V φ`).

## The construction

Laumon's construction is followed. Let `e` be the source end of `φ` (`φ.sourceEnd`).

1. **Canonical extension.** `exists_canonicalExtensionFunctor k ℓ e` (module
   `Langlands.Correspondence.Laumon.CanonicalExtensionFunctor`, Gabber–Katz, Laumon's Théorème
   (2.2.2.2)) gives a functor `Φ` from lisse sheaves on the punctured end trait to lisse sheaves
   on `𝔾_m`, together with a natural isomorphism `ε : Φ ⋙ gmEndRestriction k ℓ e ≅ 𝟭`. Put
   `F := Φ.obj V`. Then `ε.app V` identifies the pullback of `F` along
   `puncturedEndToGm k e` with `V`. The punctured end trait `puncturedEnd k e` is the same
   scheme `Spec(endField k)` for both ends, so `V` is a lisse sheaf on it for either `e`. The
   tameness of `F` at the opposite end, also provided by that theorem, is not needed.
2. **The complex.** `K := zeroExtendedShift k ℓ F` (module
   `Langlands.Correspondence.Laumon.FourierRanks`), the extension by zero `j_!F` along
   `j : 𝔾_m → 𝔸¹_k`, placed in degree `0` and shifted by `[1]`.

## The three properties

**Perversity.** `zeroExtendedShift k ℓ F` is by definition the shift by `[1]` of
`zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) F`. So its perversity is the instance of
`zeroExtensionPerverse : ZeroExtensionPerverseStatement` (module
`Langlands.Correspondence.Laumon.ZeroExtensionPerverseProof`) for the curve `X = 𝔸¹_k`
(`fourierLine k`) and the open `U = 𝔾_m` (`gmOpen k`). This uses the smoothness instance
`fourierLine_smoothOfRelativeDimension` of the module
`Langlands.Correspondence.Laumon.FourierLineFinitePointsProof`, which is why that module is
imported.

**Lisse cohomology on `𝔾_m`.** The theorem
`isAdicLisseSheaf_gm_curveCohomologySheaf_zeroExtendedShift` proves that for every `n` the
restriction to `𝔾_m` of the `n`-th cohomology sheaf of `j_!F[1]` is lisse. The shift isomorphism
`curveCohomologySheafShiftIso` (module `Langlands.Correspondence.Laumon.CurveLocalTermsShift`)
identifies `𝓗ⁿ(j_!F[1])` with `𝓗¹⁺ⁿ(j_!F)`. The restriction of the latter to `𝔾_m` is lisse by
`isAdicLisseSheaf_zeroExtendedLisseCohomology_restriction` (module
`Langlands.Correspondence.Laumon.CohomologySheafRestriction`). Lissity is transported along the
restricted isomorphism.

**Representative.** The definition `zeroExtendedShiftRepresentative` produces, from any
isomorphism between the pullback of a lisse sheaf `F` on `𝔾_m` to the punctured trait at the
source end of `φ` and `V`, a representative `LocalFourierRepresentative ℓ (zeroExtendedShift k ℓ F)
V φ`. It is defined by cases on the phase, using the restriction isomorphisms of the module
`Langlands.Correspondence.Laumon.FourierEndZeroExtension`:

- For `(0, ∞′)` (`zeroInfinity`), `zeroExtendedShift_originTraitIso ℓ F` identifies the
  restriction of `j_!F[1]` to the origin trait with `(j₀! F|_η)[1]`, where `j₀` is
  `puncturedEndToTrait k .zero`. It is composed with the image of the given isomorphism
  `F|_η ≅ V` under the extension by zero along `j₀` and the shift.
- For `(∞, 0′)` and `(∞, ∞′)` (`infinityZero`, `infinityInfinity`),
  `zeroExtendedShift_puncturedInfinityIso ℓ F` identifies the restriction of `j_!F[1]` to the
  punctured trait at infinity with `(F|_η)[1]`. It is composed with the shift of the given
  isomorphism.

In each case the given isomorphism is turned into an isomorphism of degree-zero input complexes
by `localFourierInputIso`, the image of an isomorphism of lisse sheaves under
`lisseComplexFunctor` followed by the inclusion of bounded constructible complexes. The theorem
`localFourierRepresentative` applies `zeroExtendedShiftRepresentative` to `F = Φ.obj V` and the
isomorphism `ε.app V`.

## Declarations

- `localFourierInputIso`: an isomorphism of lisse sheaves on the punctured trait induces an
  isomorphism of the input complexes `localFourierInput ℓ V ≅ localFourierInput ℓ W`.
- `zeroExtendedShiftRepresentative`: `j_!F[1]` represents `V` at the source end of `φ`, given an
  isomorphism of the pullback of `F` to the punctured trait at that end with `V`.
- `isAdicLisseSheaf_gm_curveCohomologySheaf_zeroExtendedShift`: the cohomology sheaves of
  `j_!F[1]` are lisse on `𝔾_m`.
- `localFourierRepresentative : LocalFourierRepresentativeStatement.{u}`.

## Reference

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210, `laumon-1987-fourier-weil`, (2.2.2) and Théorème (2.2.2.2), printed pp. 156–157.
