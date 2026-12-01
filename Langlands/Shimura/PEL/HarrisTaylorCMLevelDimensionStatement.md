# Relative dimension of the Harris CM level schemes

This file states, and does not prove, that every scheme representing the Library's Harris CM
moduli presheaf at a sufficiently small level is smooth of relative dimension `n - 1` over `F`.

## The statement

`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.CMLevelRelativeDimensionStatement` takes the
same parameters as `CMRepresentabilityStatement`
(`HarrisTaylorCMRepresentabilityStatement.lean`): the central simple unitary datum `D` over the
CM field `F` with totally real subfield `E`, the Harris signature charts `C`, and the named
prerequisites `preservation`, …, `htor`. It is the proposition: if

- `A` is a division algebra (`∀ a : A, a ≠ 0 → IsUnit a`), and
- `3 ≤ n`, or there is a real place `τ` of `E` other than the distinguished place
  `C.distinguished`,

then for every sufficiently small level `U : SmallCMLevel D` and every representing evidence
`R : CMLevelRepresentation … U`, the structure morphism `R.base.obj.hom : S_U ⟶ Spec F` of the
representing scheme satisfies Mathlib's `SmoothOfRelativeDimension (n - 1)`.

`CMLevelRepresentation U` (`HarrisTaylorCMRepresentabilityStatement.lean`) consists of a
componentwise admissible CM base `S_U` over `Spec F`, with smoothness and H-projectivity of its
structure morphism, and a natural isomorphism from its functor of points on the admissible
bases to the moduli presheaf at level `U`. Mathlib's `SmoothOfRelativeDimension m f` says that
`f` is, locally on source and target, given by a standard smooth algebra of relative
dimension `m`. For a scheme over a field this means smooth of pure dimension `m`.

The two hypotheses are exactly those of the published degree-bound target
`CMHarrisKottwitzCohomologyDegreeBoundStatement`
(`HarrisTaylorCMKottwitzTraceIdentityInputs.lean`), which this statement serves. No other
hypotheses on the datum are imposed.

## Scope relative to the sources

The statement is broader than the cited results. Chapter III of Harris–Taylor uses the running
assumptions of §I.7 (printed pp. 51–55, PDF pp. 59–63) without comment (printed p. 89, PDF
p. 97). In their notation `E` is an imaginary quadratic field in which `p` splits, `F⁺` is
totally real, `F = E F⁺`, and `B` is the algebra over `F`. In the Library's notation these are
`L`, `E`, `F` and `A`. Their assumptions on `B` are:

- `B` is a division algebra of dimension `n²` with centre `F`, and `B^op ≅ B ⊗_{E,c} E`;
- `B` is split at the chosen place `w` above `p`;
- `B_x` is split at every place `x` of `F` that is not split over `F⁺`;
- `B_x` is split or a division algebra at every place `x` of `F` that is split over `F⁺`;
- if `n` is even, `1 + dn/2` is congruent modulo 2 to the number of places of `F⁺` above which
  `B` is ramified, where `d = [F⁺ : ℚ]`.

Lemma I.7.1 (printed pp. 52–55) chooses the pairing so that the unitary group is quasi-split at
every rational prime not split in `E` and has the signatures recalled below.

The statement imposes only the division hypothesis and the hypothesis on `n` or the real places.
It omits the local conditions above. For example, the division hypothesis on `A` allows a local
algebra of intermediate index (neither split nor division) at a place of `F` split over `E`,
which §I.7 excludes. The statement therefore asserts the relative dimension `n - 1` for the
Library's broader data `D` and `C`, while the cited sources prove it only under their
assumptions. The classical dimension count below motivates this extension: it involves only
the archimedean signatures, which the charts `C` fix, and none of the finite-place conditions.
It is not a proof at the broader scope; see "Relation to the sources" for what a proof must
establish.

## Sources and the dimension count

- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Math. Studies 151 (2001), §III.1, printed p. 91 (one-based PDF p. 99): for
  sufficiently small `U` the moduli functor `X_U` on locally noetherian `F`-schemes "is
  represented by a smooth projective scheme `X_U/F`". Printed p. 92 (PDF p. 100): `X_U(ℂ)` is
  a finite disjoint union of copies of `G_τ(ℚ)⁺ \ (G(𝔸^∞)/U × G_τ(ℝ)⁺/U_τ)`. Lemma III.4.1,
  printed p. 111 (PDF p. 119), concerns the integral models `X_{U^p,m}` over `O_{F,w}` for
  sufficiently small `U^p` and a tuple `m` with `m_1 = 0`, that is, with no level at `w`.
  Such an `X_{U^p,m}` is smooth over `O_{F,w}`. Fix a closed point `s` of its geometric special
  fibre. After base change to the completion of the maximal unramified extension of `O_{F,w}`,
  the formal completion at `s` is the universal formal deformation space of the Barsotti–Tate
  `O_{F,w}`-module `𝒢_s`. This integral result supports the deformation-theoretic route to the
  dimension, but the statement here concerns only schemes over `F`. Registered as
  `harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
  `5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), §1, printed p. 655 (PDF p. 3): with `n(i) = dim_ℂ V_1`,
  one has `n(i) + n(i') = n`, and `G_0` is isomorphic over `ℝ` to `∏_j U(n(i), n(i'))`.
  Registered as `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
- R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc.
  5 (1992), §5, printed p. 391 (PDF p. 19): representability for sufficiently small level, and
  smoothness proved with the deformation theory of Grothendieck–Messing. Registered as
  `kottwitz-1992-points-shimura-finite-fields`, SHA-256
  `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.

The count is the standard one. By `HarrisSignatureCharts.compatible`, the involution of `A`
becomes, at the distinguished real place, the adjoint for the diagonal Hermitian form with
`n - 1` positive and one negative entry (`signatureAdjoint n (n - 1)`), and at every other real
place of `E` the adjoint for a definite form (`signatureAdjoint n n`). These positive-first
signatures `(n - 1, 1)` and `(n, 0)` are the negatives of Harris–Taylor's invariants
`(1, n - 1)` and `(0, n)` (Lemma I.7.1, printed p. 53). Negating a Hermitian form `J` swaps its
signature `(p, q)` to `(q, p)`. It changes neither the adjoint involution `x ↦ J⁻¹ x* J` nor
the product `p q`. So the real unitary group is `U(n - 1, 1)` at the distinguished place and
the compact `U(n)` at the others. The symmetric space of `U(p, q)` has complex dimension
`pq`. The compact factors contribute only a point, and the single noncompact factor
`U(n - 1, 1)` contributes the open unit ball in `ℂ^{n-1}`, of complex dimension
`(n - 1) · 1 = n - 1`. So the space `G_τ(ℝ)⁺/U_τ` of Harris–Taylor (printed p. 92) is
this ball.

By printed p. 92, `X_U(ℂ)` is a finite disjoint union of copies of
`G_τ(ℚ)⁺ \ (G(𝔸^∞)/U × G_τ(ℝ)⁺/U_τ)`. The factor `G(𝔸^∞)/U` is discrete, so each connected
component of `X_U(ℂ)` is the quotient of the ball by a discrete subgroup of `G_τ(ℚ)⁺`, and
has complex dimension `n - 1`. The same products count first-order deformations. At a point
of the classical moduli problem, after Morita reduction, the Lie algebra of the abelian
variety has multiplicities `p_τ` and `q_τ` at the two complex embeddings above each real place
`τ`. The polarized, `B`-equivariant first-order deformations of its Hodge filtration form a
space of dimension `Σ_τ p_τ q_τ = n - 1`. Kottwitz (1992) writes the degrees of the cohomology as
`0 ≤ i ≤ 2 dim S_K` (§1, p. 655; §5, p. 661; (6.1), p. 664), and `dim S_K = n - 1` in this
setting.

## Relation to the sources

- The sources assert smoothness and the dimension for their own moduli problem on all locally
  noetherian `F`-schemes. Here the assertion concerns any representing evidence `R` for the
  Library's moduli presheaf at level `U`. That presheaf is defined only on the componentwise
  admissible bases, and the representing scheme `R.base` must itself be such a base
  (`HarrisTaylorCMRepresentabilityStatement.md`). Two representing evidences at the same level
  have bases isomorphic over `Spec F`, by Yoneda's lemma in that category. Relative dimension
  is invariant under such isomorphisms, so the statement does not depend on the choice of `R`.
- Yoneda's lemma transports the classical dimension to `R.base` when two conditions hold.
  First, the classical scheme `X_U` is a componentwise admissible CM base. Second, its functor
  of points restricted to the admissible bases is naturally isomorphic to the Library's moduli
  presheaf at level `U`. Then `R.base` and `X_U` are isomorphic over `Spec F`. A proof by this
  route establishes both conditions.
- A direct route works with the Library's restricted polarized PEL presheaf itself. It must
  identify the first-order deformation fibres of that presheaf, the fibres of restriction from
  dual-number points to their closed points, with the polarized, `A`-equivariant deformations
  of the Hodge filtration. The Lie multiplicities, which the determinant condition
  `Langlands.Shimura.CentralSimpleUnitaryData.HarrisTaylorCMRationalLieDeterminantCondition`
  ties to the charts `C`, supply the ranks for that calculation.
- The statement does not assert that a representing scheme exists: that is
  `CMRepresentabilityStatement`. At a level without representing evidence it says nothing.

## Use in the Library

`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.cmHarrisKottwitzCohomologyDegreeBound_of_inputs`
(`HarrisTaylorCMCohomologyDegreeBoundReduction.lean`) uses the statement for the chosen
representing scheme `chosenCMLevelRepresentation … q U`. From it, the geometric level
`(cmGeometricSchemeTower … q).obj U` has dimension at most `n - 1`.
