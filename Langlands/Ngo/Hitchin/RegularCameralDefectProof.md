# Computing the Picard defect before choosing a pointed chart

`regularCameralDefect` proves `RegularCameralDefectStatement`. It applies the local comparisons of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§3.7.5–3.8.3 (pp. 47–49), and the normalized comparison of §§4.8–4.9 (pp. 68–70) at a geometric point of an arbitrary generically regular family.

## Existence of a component

`exists_regular_splitComponent` starts with a nonempty regular open on the curve over an algebraically closed field. The split cameral cover is finite, flat, surjective and étale over that open. `reduced_dim` gives reducedness. Normalize the cover using `splitCameralNormalization`. Over the regular open the normalization map is an isomorphism by `split_normalization_regular`. Surjectivity of the cover then gives a point of the regular part of the normalization. The projection of this nonempty open to the spectrum of the field is surjective and locally of finite type, so `LangWeil.SpaceFamily.exists_lift_of_surjective` gives a rational point there.

The toral and splitting coordinates are the two projections of the image of this point. The cameral pullback square puts the toral value over the regular open. Lift the deck action by `normalizedAction` and take the inertia and stabilizer of the connected component containing this point. These data define a `SplitComponent`.

## The kernel and conductor formulas

At the given geometric parameter `FramedFibre.regularOpen_special_nonempty` supplies the open. `toralTwistCover` and the properties of twisting supply the hypotheses on the cover. The rest of the proof works for every component and marking as in the statement.

Choose adapted frames. `tameComponentDiscs` supplies a smooth affine restriction of units and the disc comparisons for the fixed map for each basis. On this particular map, `cameralPicardSupport` provides section arcs, local kernels, the support and the sums. Its degree calculation uses `lineFrameDegree`. Its product assertion applies by `picardDiscProduct` on the proper curve. The dimension of the resulting representative witnesses `HasGlobalDefect`, so `globalDefect_eq_iff` identifies the numerical invariant.

Here the kernel classifies torsors with a trivialization of the torsor
induced by the fixed map \(j\). Its smooth representing group is isomorphic
to the product of the local kernels at the finite set \(T\) of points
outside the regular open. Write \(d_i\) for the order of the full root
discriminant, \(c_i\) for the arc conductor and \(\delta_i\) for the local
Lie defect. At every point the arc data give \(2\delta_i+c_i=d_i\).
The set \(T\) is exactly where \(d_i>0\), and at these points the local
kernel has dimension \(\delta_i\). For \(m\) the value of `cameralDelta`,
the support and degree calculations give
\[
  m=\sum_{i\in T}\delta_i,\qquad
  2m=\sum_{i\in T}(d_i-c_i)=\#\Phi\deg D-\sum_{i\in T}c_i .
\]
The degree formula is in the integers. These conclusions use neither a
finiteness hypothesis on the fixed torus subgroup nor the two geometric
premises for the rank calculation.

## Ranks at regular marks

Suppose the torus subgroup fixed by the component stabilizer is finite
and formally unramified. Apply `componentFrameLevel` to the same marked
component. Its `RegularFrameModels` conclusion compares any given models
at any regular mark. Framing preserves the abelian rank and adds the
character lattice rank \(e\) to the affine rank. Under `UnframedPicardPremise`
these models exist. Applying the second part to the same evaluation,
restriction of units, disc comparisons and product gives `RegularFrameLevel`
under `UnframedPicardPremise` and `NeutralNormPropernessPremise`. Thus the
unframed affine rank is \(m\), and at each regular mark there is a framed
model of affine rank \(e+m\), with the equivalences for all rank indices
specified by `RegularFrameLevel`.
