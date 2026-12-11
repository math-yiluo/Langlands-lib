# Stable fibre matching from association at a real place

The module `Langlands.Shimura.Unitary.HarrisClozelRealAssociatedStableMatching` (namespace
`Langlands.Shimura.HarrisClozel`) shows that two functions associated in the sense of the
Library's `Langlands.Shimura.ClozelRealPlace.IsAssociated` (module
`Shimura/Unitary/HarrisClozelRealPlaceInputs`) satisfy the stable fibre matching predicate
`IsStableFibreMatching` (module `HarrisClozelAbstractStableMatching`). The first is Clozel's
association of a function on `GL_n(ℂ)` with a function on a real unitary group (Clozel 1991,
(4.15)(i), printed p. 125), stated with stable orbital integrals whose centralizer measures have a
common density for the trace form. The second is the form of matching used to compare the fibres
of the twisted norm. Before the matching, the module shows that every Haar measure on the
relevant twisted centralizers has such a density.

## Setting

`n` is a natural number, `MatrixAlgebra n = Unit → M_n(ℂ)` and `ComplexGroup n` is its group of
units `GL_n(ℂ)`, with the Borel σ-algebra (`ClozelRealPlace.complexGroup_borelSpace`). The
involution `σ : AlgebraInvolution ℝ (MatrixAlgebra n)` is of signature type: the hypothesis
`hσ : ∀ X, σ X () = signatureMatrix n p * star (X ()) * signatureMatrix n p` says that `σ` is
`X ↦ J_p X^* J_p`. `θ = σ.inverseUnits` is `g ↦ σ(g)⁻¹` on `GL_n(ℂ)`, `U = σ.unitary` is the
unitary group of `σ` and `j = σ.unitary.subtype` its inclusion. `twistedCentralizerLie σ δ` and
`unitaryCentralizerLie σ γ` are the Library's Lie algebras of the twisted centralizer of `δ` and
of the centralizer of `γ` in `U`. `HasTraceDensity μ mat V c` is the Library's statement that `μ`
has density `c` at the identity for the trace form `Re tr(XY)` on `V`.

## Definitions

- `twistedCentralizerTraceDensity σ hσ ht hN μ`: for a point `δ` of `GL_n(ℂ)` whose twisted norm
  `δ θ(δ)` is a regular (`ht : ClozelRealPlace.IsRegular t`) point `t` of `U` (`hN`) and a Haar
  measure `μ` on `twistedCentralizer σ.inverseUnits δ`, a real number `c` such that `μ` has
  trace density `c` on `twistedCentralizerLie σ δ`, chosen by
  `exists_hasTraceDensity_twistedCentralizer`.

## Results

- `complexGroup_locallyCompactSpace`, `complexGroup_secondCountableTopology`: `GL_n(ℂ)` is
  locally compact and second countable, being open in `M_n(ℂ)` (the Library's
  `finiteAlgebra_isOpenEmbedding_unitsVal`).
- `exists_hasTraceDensity_twistedCentralizer σ hσ ht hN μ`: in the setting of the definition,
  there is `c : ℝ` such that `μ` has trace density `c` on `twistedCentralizerLie σ δ`, for the
  map sending `h` to its matrix.
- `hasTraceDensity_twistedCentralizerTraceDensity`: `μ` has trace density
  `twistedCentralizerTraceDensity σ hσ ht hN μ`.
- `hasTraceDensity_transportOrbitSubgroupMeasure h m mat V c`: carrying a measure `m` along an
  equality of subgroups `h : H' = H` (the Library's `transportOrbitSubgroupMeasure`) does not
  change whether it has trace density `c`.
- `isStableFibreMatching_of_isAssociated_real σ hσ hA hreg hy₀ rD rU gU hgU`: let `φ` on
  `GL_n(ℂ)` and `f` on `U` be associated for measures `μG` and `μU`
  (`hA : ClozelRealPlace.IsAssociated σ μG μU φ f`). Let `p` be a `θ`-fixed point of `GL_n(ℂ)`
  that is regular (`hreg : ClozelRealPlace.IsRegular p`, separable characteristic polynomial)
  and whose centralizer is commutative. Let `y₀` be a point of the fibre
  `twistedNormFibre θ p = {y | y θ(y) = p}`, `rD` representatives of the `θ`-conjugacy classes
  of the fibre, `rU` representatives of the `U`-conjugacy classes of the stable set of `p` in
  `U`, and `gU l` elements of `GL_n(ℂ)` with `j (rU.rep l) = (gU l)⁻¹ p (gU l)`. Then
  `IsStableFibreMatching hθ hp hC hj hrange hjθ hy₀ rD rU gU hgU μG μU φ f` holds, with
  `θ = σ.inverseUnits.toMonoidHom`. The structural hypotheses `hθ`, `hp`, `hC`, `hj`, `hrange`,
  `hjθ` of `IsStableFibreMatching` are implicit arguments.

## Proof

**Density.** After rewriting `σ` as the Library's `productUnitaryInvolution Unit n (fun _ => p)`
(`eq_productUnitaryInvolution`), the twisted centralizer of `δ` is isomorphic as a topological
group to the centralizer of `t` in `U` (`twistedCentralizerEquiv`), and that to the matrix image
of the centralizer (`rangeHomeomorph` of `isClosedEmbedding_centralizerUnitHom`). The trace form
is nondegenerate on the centralizer Lie algebra (`unitaryCentralizerLie_eq_skewCommutant` and
`productMatrixTraceForm_nondegenerate_skewCommutant`, using that `t` is regular so its matrix is
semisimple), so the Library's `exists_hasTraceDensity_of_isExpLieAlgebra` gives a Haar measure
`η` with trace density `1`. The twisted centralizer is locally compact and second countable, as
a closed subgroup of `GL_n(ℂ)`, so Haar uniqueness (`isMulLeftInvariant_eq_smul`) gives
`μ = a • η` with `a = haarScalarFactor μ η`. Then `μ` has density `a`
(`HasTraceDensity.nnreal_smul`), and the Lie algebras agree by `twistedCentralizerLie_eq`.

**Matching.** `IsStableFibreMatching` asks, for every right-invariant Haar measure `mC` on the
`θ`-centralizer of `y₀` and all quotient measures compatible with the centralizer measures
transported from `mC`, that the sum of the twisted orbital integrals of `φ` over `rD` equal the
sum of the orbital integrals of `f` over `rU`. The proof reads this as one instance of the third
clause of `hA`:

- `hrange` gives `γ ∈ U` with `j γ = p`. The twisted norm of `y₀` is `p`, which is regular, and
  `c = twistedCentralizerTraceDensity ... mC` is a trace density of `mC`.
- The unitary stable class `UnitaryStableClass σ μU γ c` has the representatives `rU.rep l`,
  conjugate to `γ` by `(gU l)⁻¹`; distinctness and exhaustiveness are those of `rU`. The
  centralizer measure at `rU.rep l` is the image of `mC` under `fibreCentralizerConjEquiv`
  (module `HarrisClozelPlaceFibreCentralizers`) with conjugating element `gU l`. It has density
  `c` by `hasTraceDensity_map_unitsConj`: the matrices are conjugated by `gU l`
  (`fibreCentralizerConjEquiv_apply`), and conjugation carries `twistedCentralizerLie σ y₀` to
  `twistedCentralizerLie σ` of the twisted conjugate of `y₀` (`map_twistedCentralizerLie`).
  That twisted conjugate has norm `rU.rep l` (`AlgebraInvolution.twistedNorm_twistedConj`), so
  the Lie algebra is `unitaryCentralizerLie σ (rU.rep l)` by `twistedCentralizerLie_eq`.
  Regularity of `rU.rep l` follows from that of `p` by `isRegular_iff_and_isElliptic_iff_of_isConj`.
- The twisted stable class `TwistedStableClass σ μG y₀ c` has the representatives `rD.rep i`,
  whose twisted norm is `p`, the norm of `y₀`. Distinctness is that of `rD`. For exhaustiveness,
  if the twisted norm of `δ` is `x p x⁻¹`, then the twisted conjugate of `δ` by `x` lies in the
  fibre, so it is the twisted conjugate of some `rD.rep i` by `z`, and `δ` is the twisted
  conjugate of `rD.rep i` by `z x⁻¹`. The centralizer measure at `rD.rep i` is `mC` carried
  along the equality of `θ`-centralizers of points of the fibre (the Library's
  `twistedCentralizer_eq_of_mem_twistedNormFibre`). Its density is `c` by
  `hasTraceDensity_transportOrbitSubgroupMeasure` and the Library's
  `twistedCentralizerLie_eq_of_sameRegularNorm`.
- The twisted norm of `y₀` is `p`, conjugate to `γ`, and the third clause of `hA` at `γ`, `c`,
  these two classes and `y₀` is the required equality.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991): stable twisted orbital integrals in Section 4.3, (4.14), and
association of functions in Section 4.4, (4.15)(i), printed p. 125, where the centralizer
measures are normalized compatibly on both sides. The Library's `ClozelRealPlace.IsAssociated`
is its formal version at a real place, with the normalization by a common trace-form density.
This module derives from it the form of matching on one fibre of the twisted norm, with all
representatives and conjugating elements and an arbitrary Haar measure on the centralizer, which
is how the comparison of the twisted and unitary trace formulas uses it. The existence of a trace
density for every Haar measure is the standard fact that Haar measures on a Lie group are the
multiples of the measure attached to a nondegenerate form on the Lie algebra. The derivation is
internal to the Library and is not stated separately by Clozel.

## Scope

- Only the matrix model `M_n(ℂ)` with an involution of signature type, not an algebra identified
  with `M_n(ℂ)` by a chart.
- Only `θ`-fixed points `p` that are regular and have commutative centralizer in `GL_n(ℂ)`.
- `twistedCentralizerTraceDensity` is a chosen density; the module does not prove that it is
  unique.
