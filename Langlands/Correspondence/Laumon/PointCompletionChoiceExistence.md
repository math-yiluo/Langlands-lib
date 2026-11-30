# Existence of completion choices at closed points of curves

Module `Langlands.Correspondence.Laumon.PointCompletionChoiceExistence`, namespace
`Langlands.Henniart.Laumon`. It proves that the choices with which
`Langlands.Correspondence.Laumon.EulerPoincare` computes local Swan conductors exist. Such a
choice (`PointCompletionChoice C z`) is an affine open `W ∋ z`, a maximal ideal `Q` of the
integral closure `B` of `Γ(C, W)` in the separable closure of the function field `K(C)` lying
over the prime of `z`, and a completion datum at `Q` (`PlaceCompletionDatum`). The datum is a
finite field `κ`, a dense valued embedding of the decomposition field of `Q` into `κ((t))`, an
extension to the separable closures, and the induced isomorphism of Galois groups. Over a closed
point of a smooth curve over a finite field the completion of the local ring is `κ[[t]]` with `κ`
the residue field (Serre, *Local Fields*, II §4, Theorem 2, p. 33). The Library's
`PlaceCompletionStatement` packages the completed and Galois-theoretic data at a place. The
module proves `PointCompletionChoiceExistenceStatement`, stated in `LocalTermsInputs`
(`pointCompletionChoiceExistence`).

## Results

- `nonempty_pointCompletionChoice_of_isDedekindDomain`. Let `C` be an integral scheme whose
  function field has nonzero characteristic. Let `z` be a point with finite residue field and `W`
  an affine open containing `z` whose ring of sections `Γ(C, W)` is a Dedekind domain, such that
  the prime ideal `p` of `z` in `Γ(C, W)` is nonzero. Then `PointCompletionChoice C z` is
  nonempty, with chart `W`.

  Proof. `K(C)` is the fraction field of `Γ(C, W)` (`functionField_isFractionRing_of_isAffineOpen`).
  Since `z` has finite residue field, `Γ(C, W)/p` is finite and `p` is maximal. The map
  `Γ(C, W) → B` is injective, because `Γ(C, W) → K(C) → K(C)^sep` is. Its kernel is therefore
  contained in `p`, and since `B` is integral over `Γ(C, W)`, lying-over
  (`Ideal.exists_ideal_over_maximal_of_isIntegral`) gives a maximal ideal `Q` of `B` above `p`.
  The Library theorem `placeCompletion` (the proof of `PlaceCompletionStatement`) applies to the
  Dedekind domain `Γ(C, W)` with fraction field `K(C)`, the nonzero prime `p` with finite residue
  ring, and the place `Q`. It provides the field `κ` and the embeddings `ι₀`, `ι`, the
  isomorphism `φ` and their clauses, from which the completion datum is assembled.

- `isDedekindDomain_of_smoothOfRelativeDimension_one`. Let `k` be a field and `X` an integral
  scheme over `k`, smooth of relative dimension one and locally of finite type. Then for every
  nonempty affine open `W` of `X`, `Γ(X, W)` is a Dedekind domain.

  Proof. The scheme is locally noetherian, and its topological Krull dimension is at most one
  (`topologicalKrullDim_le_of_smoothOfRelativeDimension`), hence so is the Krull dimension of
  `Γ(X, W)`. The local rings of the smooth scheme are integrally closed
  (`isIntegrallyClosed_stalk_of_smooth`), so `Γ(X, W)` is a Dedekind domain
  (`isDedekindDomain_of_isAffineOpen_of_isIntegrallyClosed_stalk`).

- `primeIdealOf_ne_bot_of_smoothOfRelativeDimension_one`. Let `k` be a finite field and `X` as
  above. If `z` is a point of `X` with finite residue field and `W` an affine open containing
  `z`, the prime ideal of `z` in `Γ(X, W)` is nonzero.

  Proof. The point `z` is closed (`Scheme.Hom.finitePoints_eq_closedPoints`), so its local ring
  has dimension one (`ringKrullDim_stalk_eq_one_of_smoothOfRelativeDimension_one`). If the prime
  of `z` were zero, `z` would be the generic point (the prime of the generic point in `Γ(X, W)`
  is zero, and `IsAffineOpen.fromSpec` recovers a point from its prime). The local ring at the
  generic point is the function field, of dimension zero, a contradiction.

- `nonempty_pointCompletionChoice`. Let `k` be a finite field and `X` an integral scheme over `k`,
  smooth of relative dimension one and locally of finite type. Then every point `z` of `X` with
  finite residue field has a `PointCompletionChoice`.

  Proof. Choose an affine open `W ∋ z`. By the two previous results `Γ(X, W)` is a Dedekind
  domain and the prime of `z` in it is nonzero. Finally `k → K(X)` is an injective ring map, so
  `K(X)` has the nonzero characteristic of `k`. The first result applies.

- `pointCompletionChoiceExistence`: `PointCompletionChoiceExistenceStatement` holds. Its
  hypotheses include those of `nonempty_pointCompletionChoice`, which proves it.
