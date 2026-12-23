# The pinned twist of `GL₂` over `ℝ`

The module `Langlands.Stabilization.Local.WeightedReal.PinnedGLCheck` states
`PinnedGLCheckStatement`, which evaluates the Library's real twisted objects
(the twisted space `rationalTwist`, its centralizers and the equisingular
density `equisingularDensity` of the module `Equisingular`) on a nontrivial
twist: the pinned outer automorphism `θ(g) = J ᵗg⁻¹ J⁻¹` of `GL₂` over `ℝ`.
The module states the result and does not prove it.

## Objects

All in the namespace `Langlands.Stabilization.Local.WeightedReal.PinnedGL`.

- `group` is the general linear group scheme `GL₂` over `ℝ`
  (`GeneralLinear.groupScheme (Fin 2) (CommRingCat.of ℝ)`); `locallyOfFiniteType`
  and `isAffine` record that it is locally of finite type and affine (from the
  Library's `GeneralLinear.smoothStatement` and
  `GeneralLinear.isAffine_groupScheme`), as `equisingularDensity` requires.
- `points : rationalPoints group ≃* GL (Fin 2) ℝ` is the Library's
  `GeneralLinear.rationalPointsEquiv`: a real point is an invertible real
  `2 × 2` matrix.
- `J` is the invertible matrix `[[0, 1], [-1, 0]]`, with inverse
  `[[0, -1], [1, 0]]`.
- `twist : group ≅ group` is `adjointAt (GeneralLinear.contragredientIso …)
  (points.symm J)`: the contragredient automorphism `g ↦ ᵗg⁻¹` of the group
  scheme followed by the inner automorphism of the real point `J`.
- `upper b` is the unipotent matrix `[[1, b], [0, 1]]`.
- `centralPoint c` is the real point with matrix `c · 1`, for `c ∈ ℝˣ`.

## Statement

`PinnedGLCheckStatement` is the conjunction of eight clauses. Twisted
conjugation is the Library's `rationalTwist twist`, with
`conj x y = x⁻¹ y θ(x)`.

1. On real points, `θ(x) = J · ᵗx⁻¹ · J⁻¹`: `points` of the image of `x` under
   `twist` is `J * matrixContragredient (points x) * J⁻¹`.
2. `θ` preserves the upper triangular matrices: if the `(1, 0)` entry of `x`
   is zero, so is that of `θ(x)`.
3. `θ` preserves the diagonal matrices: if both off-diagonal entries of `x`
   are zero, so are those of `θ(x)`.
4. `θ` fixes every `upper b`. With 2 and 3, `θ` preserves the standard
   pinning (the upper triangular Borel subgroup, the diagonal torus and the
   simple root vector).
5. Twisted conjugation of the origin: `conj x 1 = centralPoint (det x)⁻¹`,
   i.e. `x⁻¹ θ(x) = det(x)⁻¹ · 1`.
6. The twisted centralizer of the origin is the symplectic group of `J`:
   `x` lies in `(rationalTwist twist).centralizer 1` if and only if
   `x J ᵗx = J`.
7. The same centralizer is `SL₂(ℝ)`: `x` lies in it if and only if
   `det x = 1`.
8. The density of the equisingular weighted integral at the origin: for a
   Levi chart `D : LeviChart twist twist` of the full group with origin
   `D.z = 1`, every representing centralizer `C : RealCentralizer twist 1`,
   all real parabolic heights `A : RealParabolicHeights D R a` on Euclidean
   root data `R`, `a`, every Haar measure `dV` on `relativeSpace R a`, every
   character `ω` whose kernel contains `D.stabilizer C`, every function `f` on
   `G(ℝ)` and every `x`,
   `equisingularDensity A dV C ω f (H x) = ω(x) · f(centralPoint (det x)⁻¹) · v(H x)`,
   where `H x` is the left coset of `x` and `v = A.orbitWeight dV C`.

## Mathematical content

For an invertible `2 × 2` matrix `x` one has `x J ᵗx = det(x) J`, so
`J ᵗx⁻¹ J⁻¹ = det(x)⁻¹ x`. Hence on `GL₂` the pinned twist is
`g ↦ det(g)⁻¹ g`. It is not inner, since it inverts the centre, but it is
trivial on `SL₂`. The clauses follow from this formula:
`x⁻¹ θ(x) = det(x)⁻¹ · 1`, and `θ(x) = x` exactly when `det x = 1`, i.e.
when `x J ᵗx = J`. In clause 8 the chart's point of `1` is `D.z = 1`, so the
integrand `ω(x) f(x⁻¹ · 1 · θ(x))` of `weightedOrbit` is `ω(x) f(det(x)⁻¹ · 1)`.

## Mathematical origin

Arthur (*The endoscopic classification of representations: orthogonal and
symplectic groups*, 2013, §1.2, (1.2.1), printed p. 9) defines the
automorphism `θ̃(N)(x) = J̃ ᵗx⁻¹ J̃⁻¹` of `GL(N)`, where `J̃ = J̃(N)` is the
antidiagonal matrix with entries `1, -1, …, (-1)^{N+1}` read from the top
right corner downwards, and notes that it stabilizes the standard splitting
of `GL(N)`. For `N = 2` this matrix is `J = [[0, 1], [-1, 0]]`. The module
takes `N = 2` over `ℝ` and checks that the Library's real twisted objects
(`rationalTwist`, its centralizers and `equisingularDensity` of the module
`Equisingular`) give the expected twisted conjugation, twisted centralizer
and equisingular density for this twist. Clause 4 is the part of the
splitting statement that concerns the simple root vector, in the form of
the unipotent matrices `[[1, b], [0, 1]]`.
