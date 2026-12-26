# The rational Levi chart and finite order in the ambient realization (proof)

The module `Langlands.Endoscopy.Weighted.DiagramLeviRealizationProof` proves
`Langlands.Endoscopy.Weighted.DiagramLeviRealizationStatement` (module
`Langlands.Endoscopy.Weighted.DiagramLeviRealization`) as the theorem
`Langlands.Endoscopy.Weighted.diagramLeviRealization`. The auxiliary results
live in the namespace `Langlands.Endoscopy.Weighted.LeviRealization`.

Throughout, `F` is a nonarchimedean local field of characteristic zero with
residue characteristic `p`, `D` is a diagram reference with reductive group
`G = D.G`, and `j = twistRationalMap F G` is the embedding of the rational
points of `G` into its points over the separable closure.

## 1. No rational `p`-torsion, and prime-to-`p` finite order

`eq_one_of_pow_residueChar` shows that under `WaldspurgerGroupBound F G` a
rational point `v` with `v ^ p = 1` is trivial.

- Since `v ^ (p ^ m) = 1` for all `m ≥ 1`, the sequence `v ^ (p ^ m)` is
  eventually constant equal to `1`, so `v` is topologically unipotent.
- The local exponential theorem `localExponential` gives a topologically
  nilpotent tangent vector `X` whose exponential series sums, in every matrix
  representation `ρ`, to `ρ(v)`.
- The private lemma `tangent_bound` bounds every eigenvalue of
  `ρ.kernelDifferential F X` by a radius `R < 1` with
  `R ^ (p - 1) = ‖p‖`. It is the same argument as the private
  `eigenvalue_bound` of `Langlands.Endoscopy.Weighted.CoverLieTransfer`: put
  the eigenvalue on a maximal torus (`tangent_root_on_torus`), split the torus
  over a finite Galois extension, and apply `lattice_bound` and
  `torus_tangent_estimate`.
- With this bound, `LocalExp.forward_spectral` shows that the scaled
  differences `p ^ (-m) • (ρ(v ^ (p ^ m)) - 1)` converge to
  `ρ.kernelDifferential F X`. These terms are eventually `0`, so the
  differential is `0`. The exponential series of `0` sums to `1`, so
  `ρ(v) = 1` for every `ρ`, and `LocalExp.rational_ext` gives `v = 1`.

`diagramTorsion_of_isOfFinOrder` deduces the first conjunct of the statement.
If `u` has finite order `n` and `p ∣ n`, say `n = p k`, then
`(u ^ k) ^ p = 1`, so `u ^ k = 1` by the previous lemma. This contradicts the
minimality of the order, since `0 < k < n`. Hence `p` is coprime to the order,
and the order itself witnesses `DiagramTorsion p u`.

## 2. The rational coset

`rational_iff_mem_coset` shows that for a diagram origin `O` and a point `δ`
of the twisted space,
`Z.Rational ((B.chart O.δ).symm δ) ↔ δ ∈ twistedCoset B j.range (B.left O.x O.δ)`.

- (⇒) Write `y = (B.chart O.δ).symm δ`. Both `y` and `O.x` satisfy the
  twisted Galois equation `σ • z = c_σ z` with the same central element
  `c_σ` (`O.rational`, `Z.center`). Hence `y * O.x⁻¹` is fixed by the Galois
  group. By `GaloisPoint.mem_range_extend_iff_algebraic`, which holds because
  `G` is affine, it is the extension of a rational point, that is,
  `y * O.x⁻¹ = j g`. Then `δ = B.left (j g) (B.left O.x O.δ)`.
- (⇐) If `δ = B.left (j g) (B.left O.x O.δ)`, then the chart coordinate of `δ`
  is `j g * O.x`. The point `j g` is Galois fixed (`smul_twistRationalMap`,
  from `GaloisPoint.conjugate_extend`), and `c_σ` is central, so
  `j g * O.x` satisfies the twisted equation.

`twistRationalMap_injective` records that `j` is injective
(`GaloisPoint.extend_injective` composed with the equivalence
`rationalCoeffEquiv`).

## 3. The chart bijection

Fix a Levi realization `C` and a model `M : DiagramLeviModel C`.

- `exists_left_origin`: every Levi point is `P.L.P.left (M.f u) M.origin` for a
  rational point `u`, because the left action of the twisted space is simply
  transitive and `M.f` is an isomorphism.
- `geometric_left_origin`: the geometric coordinate of this point is
  `B.left (j u) (B.left O.x O.δ)`, by `C.coordinates.left`, `M.geometric` and
  `M.integral`.
- `geometric_injective`: the geometric coordinate is injective, since the left
  action and `j` are injective.
- `mem_coset_iff_exists`: the image of the geometric coordinate is exactly the
  rational coset of `B.left O.x O.δ`.

`chart_bijective` combines these with section 2 to prove the bijection onto the
rational points of the chart.

## 4. The rational Levi

`rationalLevi` builds the `RationalLevi P T` from `M` and the identity
`T.origin = B.left O.x O.δ`:

- the group map is `f = P.M.subtype ∘ M.f`. It is injective, its range is
  `P.M`, and `M.intersection` gives the integral subgroup as the preimage of
  `P.R.measure.K`;
- the point map is `levelPoint M`, which is `P.L.incl` composed with the
  inverse of the geometric coordinate. By `levelPoint_geometric`, it sends
  `C.coordinates.geometric x` to `P.L.incl x`;
- the map is injective on the coset (`P.L.injective`), and it sends
  `T.origin` to `P.R.point` (`M.integral`, `M.ambient`);
- left translation follows from `C.coordinates.left` and
  `C.coordinates.incl`. Right translation follows from
  `C.coordinates.right` and `incl_right`. The latter derives the
  compatibility of `P.L.incl` with right translations from `P.L.conj`, as in
  `LeviCoordinates.ambient`.

The three remaining clauses of the existential in the statement are then
`rfl`, `levelPoint_geometric`, and section 2 rewritten with
`T.origin = B.left O.x O.δ`.

## 5. Prime-to-`p` torsion in the ambient realization

`ambient_torsion` proves the finite-order clause for a Levi point `x` whose
geometric twisted coordinate has finite order. Let `w = R.x (P.L.incl x)`.

1. `AmbientUnitPosition.power` gives an ambient point `δ₀ : P.R.X` and a
   positive exponent `k` coprime to `p` with `R.x δ₀ ^ k = R.i g₀`.
   The chart laws for `P.R.space` and `TwistedSpace.right_eq_left_ad` give
   `R.x δ₀ * R.i a = R.i (P.R.space.ad δ₀ a) * R.x δ₀`.
   Write `P.L.incl x` as a left translate of `δ₀`. By induction using this
   identity, `chart_pow_left` gives `w ^ k = R.i g₁ * R.x δ₀ ^ k`, hence
   `w ^ k = R.i g` with `g = g₁ * g₀`.
2. `g ∈ P.M`. Write `P.L.incl x = P.R.space.left a P.R.point` with `a ∈ P.M`.
   An element `s` of `P.split` commutes with `a` (`P.levi`), and `R.i s`
   commutes with `R.x P.R.point` (`M.split` and the realization laws). Hence
   `R.i s` commutes with `w`, so also with `w ^ k = R.i g`, and injectivity of
   `R.i` gives `s g = g s`.
3. `g` has finite order. `LeviCoordinates.common` gives `m > 0` and `c ∈ P.M`
   with `w ^ m = R.i c` and the `m`-th power of the geometric coordinate equal
   to `inl (C.coordinates.f c)`. Choose `n > 0` such that the geometric
   coordinate raised to `n` is `1`. Raising the second equality to `n` and
   using injectivity of `inl` gives `(C.coordinates.f c) ^ n = 1`.
   Applying `M.geometric` at `M.f.symm c` gives
   `C.coordinates.f c = j (M.f.symm c)`. Since `j` is an injective group
   homomorphism, `(M.f.symm c) ^ n = 1`. Applying `M.f` gives `c ^ n = 1`.
   Thus `R.i (g ^ (m * n)) = w ^ (k * m * n) = (R.i c) ^ (n * k) = 1`,
   and injectivity of `R.i` gives `g ^ (m * n) = 1`.
4. The rational point `u = M.f.symm ⟨g, _⟩` therefore has finite order. By
   section 1 it has some order `r` coprime to `p`, so `g ^ r = 1` and
   `w ^ (k * r) = 1`, where `k * r` is coprime to `p`.

## 6. Assembly

`diagramLeviRealization` introduces the data. It proves the first conjunct
with `diagramTorsion_of_isOfFinOrder` and the remaining conjuncts with
`chart_bijective`, `ambient_torsion`, `rationalLevi` and
`rational_iff_mem_coset`.
