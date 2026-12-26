# Generation of the proper orbital sums by induction on auxiliary groups

`orbitalGeneration` proves `OrbitalGenerationStatement`. This is the
support induction of Arthur, *A stable trace formula I*, §7, pp. 93–94,
in the distributional form of the statement. The module imports the
statement module `OrbitalGeneration` and the module
`CoefficientRecursionProof`, which proves `CoefficientRecursionStatement`
as `coefficientRecursion`. The other results it uses are private lemmas of
this module.

## The induction

The proof is by well-founded induction on `GlobalKGroup.inductionRank` of
the group at a setting. The first clause of `coefficientRecursion` says
that the group of each auxiliary setting `S.next i e` has smaller rank.
The induction hypothesis therefore gives `ResidualGenerated` at every
auxiliary setting. The next section derives `ProperGenerated` at the
given setting from it. The last section derives `ResidualGenerated` and
`Covers` at the same setting from `ProperGenerated` and the assumed
`InvariantGenerated`. This completes the induction step.

## Generation of the proper sum

Fix a target part `p`, an auxiliary group `e` and a source part `q` of
that group. `project_mem` shows that `project p q` maps the span of the
extended generators of the auxiliary family in `q` into the span of the
extended generators in `p`. It checks the generators one at a time.

* A basis vector `B q d` with `d` in the auxiliary extended elliptic
  domain projects to `imageVector p d`. If this is nonzero then `d` is
  stable and its image is a pair `⟨p, j⟩`, so the projection is `B p j`.
  Being stable, `d` lies in `Δell` of the auxiliary family, and the
  elliptic clause of `Uses` puts `⟨e, d⟩` in `lowerEll`. Hence `⟨p, j⟩`
  lies in the extended elliptic domain `ΔEell` of the target family.
* For induction `indΔ ν q` from a stable elliptic `ν`,
  `InductionTransfer` gives zero or `indΔ η p` for an elliptic image
  `η` on a target Levi. Both kinds of `EllipticImage` lie in the
  extended elliptic domain of that Levi.
* For induction from a nonstable `ν`, the third restriction law shows
  that every index with a nonzero coordinate in `indΔ ν q` is nonstable.
  `imageVector` vanishes on nonstable indices, so the projection is zero.

`proper_eq` regroups the proper sum in `p`. A pair in the fibre over `p`
is determined by its auxiliary group, source part and source index
(`source_injective`), since its target index is determined by the
image. Hence the
nonzero terms of the proper sum inject into the finite double sum over
the source parts that occur and the supports of the residual vectors of
the auxiliary families. The orbital clause of `Uses` identifies the
lower coefficient of a pair with the corresponding residual coordinate
of the auxiliary family. A term of the double sum that comes from no
pair projects to zero, since otherwise it would give a pair in the
support of the lower coefficients. `contribution_eq` then moves the
auxiliary weight past the scalars. Each inner sum becomes the weighted
projection `project p q` of the auxiliary residual.

By induction each auxiliary residual lies in the extended span of its
own family. The projection lemma and closure of the target span under
finite sums and scalars give `ProperGenerated`.

## Residual and support at a fixed setting

`inverse_transfer` shows that the inverse rows followed by the transfer
rows give the identity matrix, as in (5.4) of Arthur, §5, p. 75. In one part both rows are
change-of-basis coordinates between the bases `A p` and `B p` in the
definitions `DistributionBasis.inverse` and `DistributionBasis.transfer`.
`inverse_ind` applies the linear combination of the induced ordinary
vectors `indΓ · p` to this identity. This expresses `indΓ μ p` as a
combination of the vectors `indΔ ν p` with `ν` in the support of the
inverse row of `μ`. If `μ` is ordinary elliptic, each such `ν` lies in
`ΔEell` of the Levi. For the full group the expansion of `A p γ` in the
basis `B p` gives the same conclusion. Thus `ordinary_span_le` places
the span of the ordinary generators inside the span of the extended
generators. The residual is the difference of the invariant blocks and
the proper sum, so `residual_mem` gives `ResidualGenerated`.

For `Covers`, `generator` says that if a coordinate functional is
nonzero on an element of a span, it is nonzero on some generator, since
its kernel is a submodule.

* Applied to the invariant blocks, `generator` shows that a nonzero
  invariant coefficient lies in `Γ`. `ordinary_subset` puts `Γ` inside
  `ΓE`. It uses the elliptic inclusion `Γell ⊆ ΓEell` of
  `coefficientRecursion`, for the group and for each Levi.
* Applied to the residual in endoscopic coordinates, it gives support
  in `ΔE`.
* For the endoscopic coordinates in the quasi-split case,
  `coefficientRecursion` identifies them with the invariant
  coefficients. Otherwise the coordinates are those of the proper sum in
  the basis `A p`, and `gamma_mem` applies `generator` to it, using
  `ProperGenerated`. For a generator `B p δ` with `⟨p, δ⟩` in `ΔEell` the
  coordinate at `γ` is a transfer entry of `⟨p, δ⟩`, so `γ` lies in
  `ΓEell`. For a generator `indΔ ν p`, expand by the transfer row of `ν`.
  A nonzero coordinate at `γ` requires an ordinary constituent `μ` with a
  nonzero transfer entry, so in `ΓEell` of the Levi, and a nonzero
  restriction `resΓ γ μ`. In both cases `γ ∈ ΓE`.
