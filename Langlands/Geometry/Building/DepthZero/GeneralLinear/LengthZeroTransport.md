# Rotations of the chambers of the apartment of `GL_N`

Module `Langlands.Geometry.Building.DepthZero.GeneralLinear.LengthZeroTransport`, namespace
`Langlands.Geometry.Building.GeneralLinearParahoric`.

Take a nonarchimedean local field `F` and building data `B` of `G = GL_N` over `F`, with
normalizer `N(F)` of its maximal split torus acting on the apartment. This module shows that
every chamber of the apartment has a rotation: a point of `N(F)` that stabilizes the chamber,
whose determinant has order one, and whose powers move one vertex of the chamber through all of
its `N` vertices. Its class generates the length-zero part of the Iwahori–Weyl group
(Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University Press, 2023,
§15.1, literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`).

## The rotation package

- `IsChamberRotation B C τ x₀ y` (a structure of propositions), for `C` a set of points of the
  apartment, `τ ∈ N(F)` and points `x₀, y`:
  - `isChamber`: `C` is a chamber of the affine roots `B.affineRoots`;
  - `smul_eq`: `τ • C = C`;
  - `det_eq`: `ord_F(det τ) = 1`, where `ord_F = Plancherel.fieldOrderUnits F` and the
    determinant is taken of the matrix `toMatrixGL τ`;
  - `zpow_smul_eq_iff`: `τ^a x₀ = τ^b x₀` exactly when `N` divides `a − b` (`a, b ∈ ℤ`);
  - `setOf_isFaceOf`: the points `x` with `{x}` a face of `C` are exactly the `τ^a x₀`,
    `a ∈ ℤ`;
  - `mem`: `y ∈ C`;
  - `smul_ne`: for `N ≥ 2`, `τ y ≠ y`.

## Declarations

- `isChamberRotation_basedTransport_std`: for data `B.basedTransport σ f h` whose torus is the
  diagonal torus, the rotation `rotation F N = P_{finRotate N} · diag(1, …, 1, ϖ)` of the
  standard chamber, around `vertex 0` and moving `stdPoint`. Each field is a lemma of the
  module `Langlands.Geometry.Building.DepthZero.GeneralLinear.Rotation`.
- `IsChamberRotation.of_basedTransport`: a rotation for transported data
  `B.basedTransport σ f h` gives a rotation for `B`. The chamber and points are pulled back along
  the affine equivalence `B.basedApartmentEquiv σ f h` and `τ` along
  `normalizerPointsTransportEquiv σ f h`. The hypothesis `hdet` says that this preserves the
  determinant of `τ`.
- `exists_isChamberRotation`: for `N ≥ 1`, the apartment of any building data `B` of `GL_N` has
  a chamber with a rotation.
- `IsChamberRotation.smul`: if `τ` rotates `C` around `x₀` and moves `y`, then for every
  `m ∈ N(F)` the conjugate `m τ m⁻¹` rotates `m • C` around `m • x₀` and moves `m • y`.
- `exists_isChamberRotation_of_isChamber`: **for `N ≥ 1` and parahoric building data `P` of
  `GL_N` satisfying the apartment axioms, every chamber `C` of the apartment has a rotation
  `τ` with some `x₀` and `y`.**

## Proofs

`IsChamberRotation.of_basedTransport`: write `E = B.basedApartmentEquiv σ f h` and
`T = normalizerPointsTransportEquiv σ f h`. Then `E (n • x) = T n • E x`
(`normalizerAction_basedTransport`), so `T⁻¹ τ` acts as `E⁻¹ ∘ τ ∘ E`, and so do its integer
powers. The affine roots of `B` correspond to those of the transported data under `E`
(`transportedRoots_basedApartmentEquiv`). Chambers correspond by
`AffineRootSystem.isChamber_image_transportedRoots_iff` and faces by
`AffineRootSystem.isFaceOf_image_transportedRoots_iff`. The remaining fields follow by
injectivity of `E⁻¹`.

`exists_isChamberRotation`: the maximal split torus of `B` is conjugate to the diagonal torus by
some `g₀ ∈ G(F)` (`maximalSplitTorusConjugacy`). This gives the isomorphism `σ` with the diagonal
split torus and the inner automorphism `f` of `g₀`. On rational points `f` is conjugation by
`g₀`, so the comparison of normalizers is conjugation by `g₀` and preserves determinants.
`IsChamberRotation.of_basedTransport` then pulls back the rotation of the standard chamber.

`IsChamberRotation.smul`: `(m τ m⁻¹)^a = m τ^a m⁻¹` (`conj_zpow`). Chambers and faces are
preserved by the root-preserving affine maps `B.apartment.normalizerAffineEquiv m`
(`KPApartmentData.normalizerAffineEquiv_mem_rootStabilizer`, `AffineRootSystem.IsChamber.image`,
`AffineRootSystem.IsFaceOf.image`). The determinant of a conjugate is unchanged
(`mul_inv_cancel_comm` in the commutative group `Fˣ`).

`exists_isChamberRotation_of_isChamber`: let `τ` rotate a chamber `C₁`
(`exists_isChamberRotation`). By the simple transitivity of the affine Weyl group on chambers
(`ParahoricBuildingData.existsUnique_affineWeyl_chamber_transport`) some `w` in the affine Weyl
group maps `C₁` onto `C`. By `ParahoricBuildingData.exists_normalizerZeroComponent_normalizerAffineEquiv_eq`
and `simplyConnectedNormalizerAffineWeyl` (Kaletha–Prasad, Theorem 7.5.3(2)), `w` is the action
of a point `m ∈ N(F)`, so `m • C₁ = C` and `IsChamberRotation.smul` applies.
