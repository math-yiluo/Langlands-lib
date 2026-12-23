# Comparison of orbital normalizations for SL₂ at a single point

This module, namespace `Langlands.Stabilization.Elliptic.SL2.NormalizationProof`, holds the
pointwise part of the comparison in [`NormalizationStatement`](Normalization.md). There are two
normalizations of the orbital integral at an adelic point $x$ of a strongly regular elliptic
class of $\mathrm{SL}_2$:

* the general one of a `RegularOrbitalData` for the trivial inner twisting
  `InnerIdentification.refl (group F)`
  ([`RegularOrbitalData`](../RegularOrbitalData.md)). Here the centralizer measure at $x$ is
  carried from the torus of the reference representative `z.rep` by `InnerIdentification.Carried`;
* the trace-indexed one of an `OrbitalData` ([`Orbital`](Orbital.md)) whose centralizer measures are
  `Transported` from the norm-one tori ([`Measures`](Measures.md)).

The main result, `pointwise_orbital`, says that covolume times orbital integral is the same in
both. No hypothesis is needed beyond those of the two structures.

Notation: $F$ is a number field, $A=\mathbb A_F$, $\bar F$ = `AlgebraicClosure F`,
$\bar A=\bar F\otimes_F A$. Write $d=(p\,E).d$ for the nonsquare of the presentation of a
quadratic field $E$, $T_d$ = `schemeTorus d` for the norm-one torus, and $w_0$ for a regular
point of $T_d(F)$, i.e. one with nonzero imaginary part. Then $\gamma_0$ = `embed d w₀` is its
matrix.

## Orbital integrals of the identity twist (section `Orbits`)

For a topological group $H$ and orbital measures `RegularOrbitalMeasures (MonoidHom.id H) dg S`:

* `orbitalValue_eq_of_isConj`: under `CentralizerMeasuresConjugate`, points of $S$ in one
  conjugacy class have equal orbital integrals. The compatible quotient measure at the
  conjugate point is the image of the one at the original point, by
  `isCompatible_map_twistedConj` and `IsCompatible.unique`, and then
  `twistedOrbitalIntegral_map_conj` applies.
* `exists_conj_mem_support`: a nonzero orbital integral at $x$ gives $g$ with
  $g^{-1}xg$ in the support of $f$.
* `orbitalValue_smul`: if $m_1$'s centralizer measure at $x$ is $c$ times $m_2$'s, then
  $m_2$'s orbital integral at $x$ is $c$ times $m_1$'s. This uses `IsCompatible.smul_eq_smul`
  and `twistedOrbitalIntegral_smul_measure`. `orbitalValue_smul_of_eq` is the same statement
  for orbital measures on two equal loci.

`exists_haar_eq_smul`: two Haar measures on the adelic points of an affine group of finite type
differ by a nonzero factor in $\mathbb R_{\ge0}$. The factor is Mathlib's `haarScalarFactor`.

## Classes and the trace index

* `refl_image`: for the trivial twisting, the image of a strong class `z` is `z.geometric`.
* `cl_above`: `I.cl t = geometric (I.above t).val.2.val`, from `I.cl_spec`.
* `rep_stable`: if `(e t).geometric = I.cl t` for all `t`, the representative of `e t` has
  geometric class `geometric (I.above t).val.2.val`.
* `tauOne_eq_two`: given `StrongIndexStatement`, a strong representative `r` whose geometric
  class is that of a regular norm-one point has
  `tauOne (torusAction r.a) (torusAction_open r.a) = 2`. The torus of `r.a` is a norm-one torus
  and its simply connected cover map is an isomorphism (both from `StrongIndexStatement`). So
  `normOne_kottwitzGroup` ([`DualProof`](DualProof.md)) gives a fixed dual of order $2$, with
  Galois action through the sign character of $E$. The kernel of the action is the fixing
  subgroup of $E$ (`ComparisonProof.isSign_of_coordinate`, `ComparisonProof.torusAction_ker`).
  `SL2CoefficientProof.kerOne_card_eq_one` then shows that the term `kerOne` of `tauOne`
  is trivial.

## Conjugation by a rational invertible matrix

* `conjSL h : SL(2,R) →* SL(2,R)`, $g\mapsto hgh^{-1}$ for $h\in\mathrm{GL}_2(R)$, with
  `toGL_conjSL`, `map_conjSL` (base change by a ring map, where `glMap φ` is
  $\mathrm{GL}_2(\varphi)$), `conjSL_conjSL` and `conjSL_one`.
* `conjTrans F h`, for $h\in\mathrm{GL}_2(F)$, is conjugation by the image of $h$, as a natural
  transformation of the functor of points of `SpecialLinear.functor (Fin 2) F`.
  `conjHom F h : group F ⟶ group F` is the induced endomorphism of the group scheme, obtained
  from `Corepresented.groupSchemeMap`.
* `coordinates_conjHom`: on $A$-points, `conjHom F h` is `conjSL` by the image of $h$ in
  $\mathrm{GL}_2(A)$. `conjHom_comp` (`conjHom F h ≫ conjHom F k = conjHom F (k * h)`) and
  `conjHom_one` follow by `Corepresented.hom_ext_affinePoints`.
* `rationalCoordinates_conjHom`, `rationalCoordinates_rationalSection`
  (`rationalSection d z` has coordinates `embed d z`), `rationalSection_conjHom` and
  `comp_conjHom_inv` translate between rational sections and matrices.
* `range_comp_le_pointCentralizer`: if the range of $i:H\to G$ centralizes a section $x$ of $G$,
  then the range of $i\gg\alpha$ centralizes $x\gg\alpha$.

## The torus isomorphism (section `Torus`)

* `exists_conjHom`: for $w_0$ regular and a rational section $x$ of `group F` in the geometric
  class `geometric w₀`, there is $h\in\mathrm{GL}_2(F)$ with
  `rationalSection d w₀ ≫ (conjHom F h).hom.hom = x`. The proof combines `rational_fibre_iff`
  ([`DeterminantProof`](DeterminantProof.md)) with the rational conjugacy part of
  `Endoscopy.EllipticSL2.conjugacy`.
* Given a strong representative `r` and such an `h` with
  `hh : rationalSection d w₀ ≫ (conjHom F h).hom.hom = r.element`:
  * `torusHom` lifts `schemeEmbed d ≫ conjHom F h` through `r.a.inclusion`, which represents
    the centralizer of `r.element` (`IsRepresentedBy.liftOfLE`). Its range centralizes
    `r.element` by `range_schemeEmbed` and `range_comp_le_pointCentralizer`.
  * `torusInv` lifts `r.a.inclusion ≫ conjHom F h⁻¹` through `schemeEmbed d`, which represents
    the centralizer of `rationalSection d w₀`.
  * `torusHom_comp` and `torusInv_comp` record the two factorizations.
  * `torusIso : (schemeTorus d).toGrp ≅ r.a.torus.toGrp` is the resulting isomorphism. Both
    composites are identities because the two inclusions are monomorphisms and
    `conjHom` is multiplicative.

## Agreement of the two identifications (sections `Algebra` and `Comparison`)

* `commute_shape`, `commute_of_shape`: let $R$ be a commutative ring and $c_2\in R$ a unit. A
  matrix commuting with $\begin{pmatrix}c_1&c_2\\ dc_2&c_1\end{pmatrix}$ commutes with every
  $\begin{pmatrix}a&b\\ db&a\end{pmatrix}$, since it has the form
  $\begin{pmatrix}u&v\\ dv&u\end{pmatrix}$.
* `conj_crux`: an identity in any group. If $GXG^{-1}=Y$, $g\beta g^{-1}=X$, $h\beta h^{-1}=Y$,
  and every element commuting with $\beta$ commutes with $E$, then
  $G^{-1}(hEh^{-1})G=gEg^{-1}$. The element $h^{-1}Gg$ commutes with $\beta$.
* `adelic_compare`: let $x$ be an adelic point. Suppose $g'\in\mathrm{SL}_2(\bar A)$ and
  $\varphi$ are as in `Carried` for the reference representative `z.rep`: $g'xg'^{-1}$ is the
  geometric point of `z.rep`, and $g'\varphi(t)g'^{-1}$ is the image of $t$ under
  `torusMap z`. Suppose $g\in\mathrm{GL}_2(A)$ and $e'$ are as in `Transported` for $w_0$:
  $g\gamma_0g^{-1}=x$ and $g\,\mathrm{embed}(w)\,g^{-1}=e'(w)$. Then
  $\varphi\circ\sigma_A=e'$, where $\sigma_A$ = `adelicPointsIso F (torusIso …)` is the map of
  adelic points induced by the torus isomorphism. The proof passes to $\mathrm{GL}_2(\bar A)$
  through the coordinates (`coordinates_extend`, `coordinates_geometricDiagonal`,
  `coordinates_extendSection`). There it applies `conj_crux` with $G$ the image of $g'$, $\beta$
  the image of $\gamma_0$ and $E$ the image of `embed (algebraMap F A d) w`. The commutation
  hypothesis is `commute_of_shape`, because the imaginary part of $w_0$ is a unit of $F$. Finally,
  extension from $A$ to $\bar A$ is injective on points (`TensorGaloisPoint.extend_injective`).

## The pointwise comparison (section `Pointwise`)

Let `m : RegularOrbitalData (InnerIdentification.refl (group F))`, `V : TorusVolumes p`, and
`M : OrbitalData I m.dg` with `M.Transported V`. Let $w_0$ be a regular point of
$T_{(p E).d}(F)$ and `z` a strong class with `z.rep.stable = geometric w₀.val`. Take $x$ in
the adelic locus of the image of `z` and also in the locus of `I.cl (I.tr ⟨E, w₀⟩)`.

* `pointwise`: there is $c\in\mathbb R_{\ge0}$ such that the centralizer measure of `M` at
  $x$ is $c$ times that of `m`, and `(V E).covolume = c * (m.dt z).covolume`. Let $\sigma$ be the
  torus isomorphism of `exists_conjHom` and `torusIso`. By `adelic_compare` the transported
  measure `(V E).full.map e'` equals `((V E).full.map σ_A).map φ`. Here
  `(V E).full.map σ_A` is the full measure of `AdelicVolume.transport (V E) σ`
  ([`AdelicVolumeTransport`](../AdelicVolumeTransport.md)), which is $c$ times `(m.dt z).full`
  by `exists_haar_eq_smul`. The covolumes then follow from
  `AdelicVolume.transport_covolume` and `AdelicVolumeProof.covolume_eq_smul`.
* `locus_eq`: the adelic locus of the image of `z` is the locus of `I.cl (I.tr ⟨E, w₀⟩)`.
* `pointwise_orbital`:
  $$\mathrm{covol}(m.dt\,z)\cdot O^{m}_x(f)=\mathrm{covol}(V\,E)\cdot O^{M}_x(f),$$
  where $O^m$ and $O^M$ are the `orbitalValue`s of `m.measures z` and
  `M.measures (I.tr ⟨E, w₀⟩)`. It follows from `pointwise` and `orbitalValue_smul_of_eq`.
