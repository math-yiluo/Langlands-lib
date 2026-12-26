# Constructing the proper family for a geometric twist

`Langlands.Stabilization.Spectral.geometricFamily` proves `GeometricFamilyStatement` of the module `Langlands.Stabilization.Spectral.GeometricFamily`. It uses `inducingSources` (the proof of `InducingSourcesStatement`), `inducingTargets` (the proof of `InducingTargetsStatement`) and `adelicRadicalCharacter` (the proof of `AdelicRadicalCharacterStatement`). Write \(\Gamma\) for `AdelicGroupPoints.rationalSubgroup F G`, the image of \(G(F)\) in \(G(\mathbb A)\).

## The index type

For a subgroup \(L\) of \(G(\mathbb A)\), the private set `orbit Γ L` consists of the conjugates \(gLg^{-1}\) with \(g\in\Gamma\), written as images of \(L\) under `MulAut.conj g`. It contains \(L\), since conjugation by \(1\) is the identity (`mem_orbit`). If \(L'\) lies in the orbit of \(L\), the two orbits are equal (`orbit_eq`). Conjugation by a product is the composite of the conjugations, so \(x(gLg^{-1})x^{-1}\) is conjugation of \(L\) by \(xg\in\Gamma\). In the other direction, \(xLx^{-1}\) is conjugation of \(gLg^{-1}\) by \(xg^{-1}\in\Gamma\).

A private structure `Source D` packages a proper source: a group scheme \(M\), affine and locally of finite type, an `InducingParabolic D M` presentation \(X\), and the condition that the rational Levi image `parabolicLeviRationalImage F X.p X.l` is different from \(\Gamma\). Its orbit is `sourceOrbit`. The index type \(\kappa\) is the range of `sourceOrbit`, a subtype of `Set (Subgroup (AdelicGroupPoints F G))`. It therefore lies in `Type`, although a source contains group schemes. For each \(k\in\kappa\) the proof chooses a source \(s_k\) with orbit \(k\) and takes its presentation as `P k`; the field `proper` is the condition in \(s_k\).

## Coverage

Let \(p\colon P_0\to G\) be a parabolic and \(m\colon M_0\to P_0\) a rational Levi whose rational image \(L\) is different from \(\Gamma\). The common Iwasawa hypothesis and the second part of `inducingSources` give an `InducingParabolic D M₀` presentation \(Y\) with `Y.l ≫ Y.p = m ≫ p`. Unfolding `parabolicLeviRationalImage`, the rational image of \(Y\) is \(L\), so \(Y\) is a proper source and its orbit is an index \(k\) with \(k\) equal to the orbit of \(L\).

- Existence: the rational Levi image of `P k` lies in its own orbit, which is \(k\), the orbit of \(L\). This gives \(g\in\Gamma\) with \(gLg^{-1}\) equal to the rational Levi image of `P k`, which is `(leviDatum (P k) B.θ).MF` by definition.
- Uniqueness: if the rational Levi image of `P k'` lies in the orbit of \(L\), then by `orbit_eq` its orbit, which is \(k'\), is the orbit of \(L\), which is \(k\).

## Targets

For an index \(k\) and a regular class \(i\) of `leviDatum (P k) B.θ`, its representative \(d\) lies in the twisted normalizer of the rational Levi image. `inducingTargets`, applied to `P k`, the geometric twist and \(d\), gives a second `InducingParabolic` presentation \(Q\) with the same Levi group scheme, a transport from `P k` to \(Q\) over `adjoint B.θ d`, and the identity between the adelic unipotent image of \(Q\) and the image of that of `P k` under `adjoint B.θ d`. These are the fields `Q`, `transport` and `conjugate`.

## Norm one

The rational Levi image lies in \(\Gamma\) (`LeviHeight.parabolicLeviRationalImage_le`), and \(\Gamma\) lies in the norm-one subgroup (`rationalSubgroup_le_normOneSubgroup`). For the adelic unipotent image, the private lemma `radical_norm` uses `characterLog_eq_zero_iff`: a point has norm one exactly when its character logarithm vanishes. The character logarithm is natural for the map from the radical to \(G\) (`characterLog_map`), and it vanishes on the radical because the radical is unipotent (`characterLog_eq_zero_of_isUnipotent`). Both subgroups lie in the norm-one subgroup, and so does their join.

## Triviality of the character

The rational Levi image lies in \(\Gamma\), where \(\omega\) is trivial by hypothesis. The first part of `adelicRadicalCharacter`, applied with the connected reductive hypothesis `D.hG`, the parabolic of the presentation, its geometric unipotent radical and the continuity of \(\omega\), shows that \(\omega\) is trivial on the adelic unipotent image. Both subgroups lie in the kernel of \(\omega\), and so does their join.
