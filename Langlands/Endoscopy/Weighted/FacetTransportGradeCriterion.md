# Eigenvalue criteria for the inertia-fixed graded coordinates

The module `Langlands.Endoscopy.Weighted.FacetTransportGradeCriterion` describes the
inertia-fixed graded coordinates `t.geometricGrade v d` of a transport `t : Transport R k` at a
position `v : ToralPoint D ℚ` (module `Langlands.Endoscopy.Weighted.FacetGeometricGrading`) as
eigenvectors of the linear action `t.act v τ` of the tame operators
(module `Langlands.Endoscopy.Weighted.FacetGeometricPieces`). These are the two conditions on
the graded pieces in the structure `Facet.GeometricGrading`: the identification of the
inertia-fixed coordinates of depth `d` with a graded piece, and the support condition
`d ∈ m⁻¹ ℤ` for a nonzero vector.

Mathematically this is the computation of the inertia invariants in a tame graded quotient.
On a graded line of depth `r` the inertia part of a tame operator acts by a root of unity
`τ.multiplier r`, and the multipliers are additive in the depth. So the inertia-fixed vectors
of depth `d` are the eigenvectors of the action of inertia on the coordinates normalized at
depth `0`, with eigenvalue the inverse of the multiplier at `d`. When inertia is generated
by one operator `τ₀` of order `m`, these are the eigenvectors of `τ₀` with eigenvalue
`ζ ^ (-n)` for `d * m = n`.

Throughout `kbar = AlgebraicClosure k` with `k` finite, a coordinate vector is
`z = (X, c) : Residues R k` with `X : ToralPoint D kbar` and `c : R → kbar`, and the root values
of the position are tame: `htame : ∀ a, ¬ ringChar k ∣ (v (root a)).den`. A vector `z` lies
in `t.geometricGrade v d` when (i) `X = 0` if `ringChar k ∣ d.den`, (ii) `c a = 0` if
`ringChar k` divides the denominator of `rootDepth v d a = d - v (root a)`, and, for every tame
operator `τ` with trivial Galois part, (iii) `X (t.weight τ χ) = τ.multiplier d * X χ` and
(iv) `c (t.index τ a) = t.residue τ a * τ.multiplier (d - v (root a)) * c a`. The action is
`t.act v τ (X, c) = (X ∘ (t.weight τ)⁻¹, c')` with
`c' b = t.residue τ a * τ.multiplier (-v (root a)) * c a` for `a = (t.index τ)⁻¹ b`.

## Elementary facts

- `TameOperator.multiplier_ne_zero`: a multiplier is a power of a unit or `1`, hence nonzero.
- `Transport.act_fst`, `Transport.act_snd`: the two components of `t.act v τ z`, by definition.
- `Transport.act_add` and `Transport.act_smul`: `t.act v τ (z + z') = t.act v τ z + t.act v τ z'`
  and `t.act v τ (c • z) = c • t.act v τ z`, componentwise. The definition
  `Transport.actLinear t v τ` is the action as a `kbar`-linear map of `Residues R k`, with
  `Transport.actLinear_apply`. `Transport.act_iterate_smul` gives the scalar compatibility for
  every iterate.
- `Transport.act_iterate_of_eq_smul`: if `t.act v τ z = c • z`, then the `n`-th iterate sends
  `z` to `c ^ n • z`, by induction on `n` with `act_smul`.

## The criteria

- `Transport.eq_zero_of_mem_geometricGrade`: if `ringChar k ∣ d.den`, every vector of
  `t.geometricGrade v d` is zero. Condition (i) gives `X = 0`. For a root `a`, if the
  denominator of `d - v (root a)` were prime to the characteristic, then so would be that of
  `d = (d - v (root a)) + v (root a)` (`TransportGeneration.tame_add`, module
  `Langlands.Endoscopy.Weighted.FacetTransportGenerationProof`). So condition (ii) gives
  `c a = 0`.
- `Transport.mem_geometricGrade_iff_smul_act`: if `¬ ringChar k ∣ d.den`, then
  `z ∈ t.geometricGrade v d` exactly when `τ.multiplier d • t.act v τ z = z` for every tame
  operator `τ` with trivial Galois part. Conditions (i) and (ii) are empty: the denominators
  of `d` and of `-v (root a)` are prime to the characteristic, hence so is that of their sum.
  By `TransportGeneration.multiplier_add`,
  `τ.multiplier (d - v (root a)) = τ.multiplier d * τ.multiplier (-v (root a))`. With this,
  (iii) and (iv) at `χ` and `a` are the components of the equation at `t.weight τ χ` and
  `t.index τ a`.
- `Transport.mem_geometricGrade_iff_act_eq`: let `(m : k) ≠ 0`, and let `τ₀` be a tame operator
  with trivial Galois part such that `τ₀.multiplier s = ζ ^ n` whenever `s * m = n`. Suppose
  that for every tame operator `τ` with trivial Galois part there is `c : ℕ` with
  `t.act v τ = (t.act v τ₀)^[c]` and `τ.multiplier s = τ₀.multiplier s ^ c` whenever
  `s * m = n`. The conclusion of `TransportGenerationStatement` (module
  `Langlands.Endoscopy.Weighted.FacetGeometricPieces`) supplies these hypotheses for the
  chosen `τ₀`, `m` and `ζ`. Then for `d * m = n`,
  `z ∈ t.geometricGrade v d` exactly when `t.act v τ₀ z = ζ ^ (-n) • z`.

  From `d * m = n` the denominator of `d` divides `m`
  (`TransportGeneration.den_dvd_of_mul_eq`), so it is prime to the characteristic, and the
  previous criterion applies. The multiplier of `τ₀` at `d` is `ζ ^ n`, which is nonzero. The
  equation for `τ₀` is `ζ ^ n • t.act v τ₀ z = z`, which is the eigenvalue equation. Conversely,
  for `τ` with exponent `c`, `act_iterate_of_eq_smul` gives
  `t.act v τ z = (ζ ^ n)⁻¹ ^ c • z`, while `τ.multiplier d = (ζ ^ n) ^ c`.
- `Transport.exists_mul_eq_of_mem_geometricGrade`: let `τ₁` have trivial Galois part with
  `t.act v τ₁ = id`, and suppose that every depth `s` with denominator prime to the
  characteristic and `τ₁.multiplier s = 1` satisfies `s * m = n` for some integer `n`. Then a
  nonzero vector of `t.geometricGrade v d` forces `d * m = n` for some integer `n`. If the
  characteristic divides `d.den`, the vector is zero by `eq_zero_of_mem_geometricGrade`.
  Otherwise `mem_geometricGrade_iff_smul_act` for `τ₁` gives `τ₁.multiplier d • z = z`. Then
  `(τ₁.multiplier d - 1) • z = 0` with `z ≠ 0`, so the multiplier is `1`.

The position equations `t.Position v` are not used.
