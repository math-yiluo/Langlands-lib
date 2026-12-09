# Nonnilpotence of spherical compression

`Langlands.Jacquet.SphericalCompressionNonNilpotentStatement` concerns
`GL_{m+1}(E)` over any nonarchimedean local field `E`. Write `𝒪` for its
valuation ring, `K₀ = GL_{m+1}(𝒪)` for the integral subgroup, and `Kₐ` for the
kernel of reduction modulo the `a`th power of the maximal ideal when `a > 0`.
Let `g = diag(d)` have strictly increasing entry absolute values. The Lean
inequalities use the multiplicative valuation, so `i < j` implies
`|dᵢ/dⱼ| < 1` and conjugation by `g` contracts the upper unipotent radical.

For an irreducible smooth complex representation `ρ` with `V^{K₀} ≠ 0`,
every power `k : ℕ` of `T = e_{Kₐ} ∘ ρ(g)` is nonzero on `V^{Kₐ}`. Here
`e_{Kₐ}` is the normalized averaging projection. Lean uses `compressionMap`
as an endomorphism of `V` and tests its powers on `Kₐ`-fixed inputs. Each
positive power takes values in `V^{Kₐ}`. The compactness argument to
`compressionMap` is supplied by `isCompact_principalLevelOpenSubgroup`.

## Mathematical origin

Casselman's compression formula intertwines `T` with the action of `g` on
the `(Kₐ ∩ M)`-fixed vectors in the unnormalized Jacquet module for the
upper triangular Borel, where `M` is the diagonal torus. The Library's
`diagonalIwahoriContraction` provides the contraction conditions for
singleton blocks, and `fixedJacquetMap_intertwines_centralEquiv` gives the
intertwining with the invertible diagonal action. At the standard Iwahori
`I ⊆ K₀`, the Iwahori fixed-vector comparison makes the Jacquet image of a
nonzero `K₀`-fixed vector nonzero. That vector is also fixed by `Kₐ`, so its
image stays nonzero under each power of the diagonal action. The Iwahori
comparison for `GL_{m+1}` uses Casselman's reductive-group formulation and
the automatic admissibility of irreducible smooth complex representations
of `GL_{m+1}(E)`.

## Sources

- W. Casselman, *Introduction to the theory of admissible representations
  of p-adic reductive groups*, draft of 1 May 1995. Theorem 3.3.1, printed
  p. 35, gives Jacquet-module admissibility. Lemma 4.1.1 and Proposition
  4.1.4, printed p. 38, give the compression formula and surjectivity of
  the projection from the compressed image. Source
  `casselman-1995-admissible-representations`, SHA-256
  `78b921fc6331ad2b75389f37d15bd5ac3399e6cfc2d7555e1a4d666e0d42612a`.
- A. Borel, *Admissible representations of a semi-simple group over a local
  field with vectors fixed under an Iwahori subgroup*, Invent. Math. 35
  (1976), 233–259. Lemma 4.7, printed p. 248, identifies the Iwahori fixed
  space with Levi-compact fixed vectors in the Jacquet module. Source
  `borel-1976-iwahori-fixed-vectors`, SHA-256
  `3ad914b1d2dc0dd892d1e566cb4b34b5abb702035824a4315cbc5f13218eb1af`.
  [Journal article](https://doi.org/10.1007/BF01390139)
- W. Casselman, *The unramified principal series of p-adic groups I. The
  spherical function*, Compos. Math. 40 (1980), 387–406. Proposition 2.4,
  printed p. 395, gives the Iwahori comparison in the reductive setting.
  Source `casselman-1980-unramified-principal-series-spherical-function`,
  SHA-256 `60da50f9b423c9dec869196e01eefaf3c1745522795bdb0f0e3042db48c21cc1`.
  [Journal article](https://www.numdam.org/item/CM_1980__40_3_387_0/)
- I. N. Bernstein and A. V. Zelevinsky, *Representations of the group
  GL(n,F) where F is a non-Archimedean local field*, Russian Math. Surveys
  31 (1976), 1–68. Theorem 3.25, printed p. 35, gives admissibility of
  irreducible smooth complex representations. Source
  `bernstein-zelevinsky-1976-representations-gln`, SHA-256
  `72dc22eb9991112936a88327f00d0f02a16a2bf8747518ca0ecfeeadd188e50c`.
  [Journal article](https://doi.org/10.1070/RM1976v031n03ABEH001532)
