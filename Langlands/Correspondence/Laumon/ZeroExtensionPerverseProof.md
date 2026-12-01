# `j_!F[1]` is perverse

The module `Langlands.Correspondence.Laumon.ZeroExtensionPerverseProof`, namespace
`Langlands.Henniart.Laumon`, proves `ZeroExtensionPerverseStatement` (module
`Langlands.Correspondence.Laumon.FourierZeroExtensionInputs`) as the theorem
`zeroExtensionPerverse`. For a finite field `k`, a prime `ℓ ≠ char k`, a smooth curve `X` over
`k` (an integral scheme, separated, quasi-compact, locally of finite type and smooth of relative
dimension `1` over `k`), an open `U` of `X` with inclusion `j : U → X` and a lisse `ℓ`-adic sheaf
`F` on `U`, the Weil realization of `j_!F[1]` is curve perverse
(`WeilComplex.IsCurvePerverse`): its cohomology sheaves `𝓗ᵃ` vanish for `a ≠ -1`, `𝓗⁰` has
finite support, and `𝓗⁻¹` has no nonzero subsheaf of finite support. Here `j_!F` is
`zeroExtendedLisse k ℓ X U F`, the extension by zero
`boundedConstructibleOpenImmersionLowerShriek` of `F` placed in degree `0`
(`lisseComplex ℓ U F`).

It imports `Langlands.MathlibBase`, `Langlands.Correspondence.Laumon.FourierZeroExtensionInputs`
(the target statement), `Langlands.Correspondence.Laumon.LissePunctualSubsheaf` (no punctual
subsheaf of `j_! M` for `M` lisse), `Langlands.Correspondence.Laumon.ZeroExtensionWeilStalk`
(`𝓗ⁿ(j_!K) ≅ j_!𝓗ⁿ(K)` for Weil complexes),
`Langlands.Correspondence.Laumon.LisseStalkDimension` (the cohomology sheaves of a Weil
realization are pullbacks of those of the complex),
`Langlands.Correspondence.Laumon.CohomologySheafRestriction` (the cohomology sheaves of a lisse
sheaf placed in degree `0`) and `Langlands.Correspondence.Laumon.CurvePerverseLocalTerms` (the
generic point of `X` is not a closed point).

## Contents

All results are theorems; the isomorphisms they use appear inside proofs or under `Nonempty`.

**Lisse sheaves in degree `0`.** For `X` over `Spec k` as above (without smoothness) and `F`
lisse on `X.left`:

- `isZero_weilHomologySheaf_lisseComplex`: `𝓗ⁿ` of the Weil realization of `lisseComplex ℓ
  X.left F` vanishes for `n ≠ 0`.
- `isLisse_weilHomologySheaf_zero_lisseComplex`: its `𝓗⁰` is a lisse Weil sheaf.

**Extension by zero.** For `U` an open of `X` and `K` a bounded constructible complex on `U`:

- `nonempty_weilHomologySheaf_openImmersionLowerShriek_iso`: the cohomology sheaves of the Weil
  realization of `j_!K` are isomorphic to those of `WeilComplex.extensionByZero` of the Weil
  realization of `K`.
- `nonempty_weilHomologySheaf_openImmersionLowerShriek_iso_extensionByZero`: `𝓗ⁿ` of the Weil
  realization of `j_!K` is isomorphic to `WeilSheaf.extensionByZero` of `𝓗ⁿ` of the Weil
  realization of `K`.
- `isZero_weilHomologySheaf_zeroExtendedLisse`: for `F` lisse on `U` and `n ≠ 0`, `𝓗ⁿ` of the
  Weil realization of `j_!F` vanishes.
- `isCurvePerverse_weilRealization_shift_zeroExtendedLisse`: for `X` a smooth curve, the Weil
  realization of `(j_!F)[1]` is curve perverse, with `j_!F` written out as
  `boundedConstructibleOpenImmersionLowerShriek` applied to `lisseComplex ℓ (openOver X U).left F`
  and `X.left` over `Spec k` through the instance `OverClass.fromOver`.

**The target.** `zeroExtensionPerverse : ZeroExtensionPerverseStatement`.

## Proofs

**Lisse sheaves in degree `0`.** The underlying sheaf of `𝓗ⁿ` of the Weil realization is the
pullback to the geometric fibre of the cohomology sheaf `𝓗ⁿ` of the complex
(`weilRealizationHomologySheafIso`). For a lisse sheaf in degree `0` that cohomology sheaf is
zero for `n ≠ 0` (`isZero_curveCohomologySheaf_lisseComplex`) and isomorphic to `F` for `n = 0`
(`curveCohomologySheafLisseComplexIso`); a pullback of a lisse sheaf is lisse.

**Extension by zero.** Weil realization commutes with extension by zero: the Weil realization of
`j_!K` is `Rj₀!` of the Weil realization of `K` (`weilRealizationOpenImmersionIso`), and `Rj₀!`
is isomorphic to `WeilComplex.extensionByZero` for a quasi-compact open immersion
(weil-conjectures' `WeilComplex.nonempty_derivedLowerShriek_iso_extensionByZero`). Since `j_!` is
exact, `𝓗ⁿ` commutes with it (`weilHomologySheafExtensionByZeroIso`). Write `R F` for the Weil
realization of `lisseComplex ℓ (openOver X U).left F`, the complex on `U` with `F` in degree `0`.
Applied to this complex, the comparison gives `𝓗ⁿ(R(j_!F)) ≅ j_!𝓗ⁿ(R F)`. For `n ≠ 0` the sheaf
`𝓗ⁿ(R F)` is zero by the first lisse lemma, so `𝓗ⁿ(R(j_!F))` is isomorphic to `j_!` of a zero
sheaf, hence zero.

**Perversity.** Let `K = j_!F`. The shift satisfies `𝓗ᵃ(R(K[1])) ≅ 𝓗^{1+a}(R K)`, from the
commutation of Weil realization with shifts (`weilRealizationShiftIso`) and weil-conjectures'
`WeilComplex.homologySheafShiftIso`. Hence `𝓗ᵃ(R(K[1])) = 0` for `a ≠ -1`, which gives the
vanishing for `a > 0` and `a < -1`, and `𝓗⁰` is zero, so its support is empty
(`WeilSheaf.support_eq_empty_of_isZero`) and finite. For a subsheaf `G ⟶ 𝓗⁻¹(R(K[1]))` of
finite support, composing with `𝓗⁻¹(R(K[1])) ≅ 𝓗⁰(R K) ≅ j_!𝓗⁰(R F)` gives a monomorphism from
`G` into `j_!` of the lisse sheaf `𝓗⁰(R F)`. The curve `X` is integral, hence irreducible, and its
generic point is not in `X.finitePoints` (`genericPoint_notMem_image_finitePoints` applied to the
set of all points of `X.finitePoints`), so `G` is zero by
`isZero_of_mono_extensionByZero_of_isLisse`.

**The target.** `zeroExtendedLisse k ℓ X U F` is defined as
`boundedConstructibleOpenImmersionLowerShriek` applied to `lisseComplex ℓ U F`; the open
subscheme `U` is definitionally `(openOver X U).left`, so the equation with
`lisseComplex ℓ (openOver X U).left F` in its place is proved by `rfl`. After rewriting with it,
the target is the previous theorem: the structure `⟨X.hom⟩` of `X.left` over `Spec k` in the
statement is the instance `OverClass.fromOver`.

The proof keeps the isomorphisms inside `theorem`s and under `Nonempty`, and states every
complex on `U` through `(openOver X U).left` rather than `U.toScheme`. These terms are
definitionally equal, but a mismatch deep inside the large functors makes the kernel unfold
them, and the check then exceeds the heartbeat limit.

## Source

The description of perverse sheaves on a smooth curve is A. A. Beilinson, J. Bernstein,
P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982), (4.0). G. Laumon, *Transformation de
Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65
(1987), 131–210, literature id `laumon-1987-fourier-weil`, uses it in the proof of Lemme
(2.2.1.1), p. 155. On p. 156 Laumon calls the open defined by the equivalent conditions of
(2.2.1.1) the lissity locus (*ouvert de lissité*) of a perverse complex `K`. In (2.3.1), p. 157,
he starts from a perverse complex `K` on the affine line `A`, takes its lissity locus `V` and
sets `F = 𝓗⁻¹(K)|V`. For `K = j_!F[1]` with `j : U → A` the inclusion of an open, `U` is
contained in `V`, and restricting Laumon's sheaf `𝓗⁻¹(K)|V` to `U` recovers `F`, by
`j^* j_!F ≅ F`; this module does not use that identity.
