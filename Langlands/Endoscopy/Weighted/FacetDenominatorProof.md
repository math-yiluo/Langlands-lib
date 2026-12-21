# Uniform denominators for a split chart: proof

Module `Langlands.Endoscopy.Weighted.FacetDenominatorProof`.

It proves `Langlands.Endoscopy.Weighted.Facet.DenominatorStatement` (stated in
`Langlands.Endoscopy.Weighted.FacetDenominator`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.denominatorStatement`. For a chart `C` that
realizes a transport table `t` and a tame coordinate map `f : C.Coordinates`,
it produces one positive integer `m` prime to the residue characteristic such
that every shift `t.shift τ a` and every finite value of a toral or root
coordinate of a rational Lie vector lies in `(1/m)ℤ`.

Notation: `K = SeparableClosure F`, `U = inertiaFixedField F` the maximal
unramified extension inside `K`, `ν` the valuation
`LocalField.algebraicExtensionAddValuation F K`, which extends the integer
order of `F`, and
`ϖ_e = B.root e` the chosen roots of the uniformizer for the indices
`e : TameIndex (ringChar k)` (positive and prime to the residue
characteristic). The auxiliary lemmas live in the namespace
`Langlands.Endoscopy.Weighted.Facet.Denominator`.

## Tame stages

- `stage B e` is the field `U(ϖ_e)` inside `K`.
- `stage_mono`: if `e ∣ m` then `U(ϖ_e) ≤ U(ϖ_m)`, since `ϖ_e` is a power of `ϖ_m`
  (`TameFrame.root_mem_adjoin_of_dvd`).
- `exists_common_stage`: finitely many elements of the tame field `B.tameField`
  lie in one stage. Each lies in some `U(ϖ_{e_j})`
  (`TameFrame.exists_mem_adjoin_root`). The product `m` of the `e_j` is again
  prime to the residue characteristic, because that characteristic is prime, and
  `stage_mono` applies to each factor.
- `stage_addValuation`: a nonzero element of `U(ϖ_e)` has value `n / e` for some
  integer `n`. It is a sum `∑_{j<e} c_j ϖ_e^j` with coefficients in `U`
  (`TameFrame.exists_sum_of_mem_adjoin_root`). The value of such a sum is that
  of its leading term, `n' + j/e` for some `j < e` and integer `n'`
  (`TameFrame.exists_leading_sum`).
- `exists_realizedBy_closure`: every tame operator `τ` is realized by an
  automorphism `σ` of `K` over `F`. Take the automorphism of the tame field
  realized by `τ` (`TameFrame.exists_realizes`) and extend it to `K`
  (`AlgEquiv.liftNormal`).

## Split coordinates of rational vectors

The coordinate map `f.coords` is only additive. The proof gets linearity over
`F` from the extension of scalars instead.

- `vec C X = C.expand.symm (GeometricLie.extend K C.G X)` are the split
  coordinates (toral part and root part) of the extension of a rational Lie
  vector `X`. `vec_eq` identifies them with the coordinates given by `f`, using
  `Chart.Coordinates.spec`: the toral part is
  `B.geometricPoint (f.coords X).1` and the root part is
  `a ↦ (f.coords X).2 a`. `vec_zero`, `vec_add` and `vec_smul` say that `vec C`
  is additive and `F`-linear, `vec C (c • X) = c • vec C X`, because the
  extension of scalars `lieKernelMapLinear` is semilinear along `F → K`.
- `coords_mem_stage`: let `e₀` be an `F`-basis of the rational Lie algebra and
  `s` a finite family generating the character lattice `D.X` over `ℤ`. Suppose
  that the coordinates `(f.coords (e₀ j)).1 (s l)` and `(f.coords (e₀ j)).2 a`
  all lie in one stage `U(ϖ_m)`. Then every toral coordinate
  `(f.coords X).1 χ` and every root coordinate `(f.coords X).2 a` of every
  rational `X` lies there. This is induction on `X` in the `F`-span of `e₀`.
  Sums are handled by `vec_add`, and multiples by `vec_smul`, because `F` lies
  in `U`. For a basis vector, the toral part is additive in the character, so
  a second induction on `χ` in the `ℤ`-span of `s` applies.
- `val_mul_eq_int`: if a tame coordinate `w` lies in `U(ϖ_m)` and
  `P.graded.val w = q` is finite, then `q · m` is an integer. Indeed `w ≠ 0`.
  `TameGrading.val_eq` identifies `P.graded.val` with `ν` on the tame field, and
  `stage_addValuation` gives `ν w = n / m`.

## Root coordinates and multipliers

- `rootCoord C b` is the `K`-linear coordinate on the root line `b`:
  `v ↦ (C.expand.symm v).2 b` (`rootCoord_apply`). `expand_symm_root` and
  `rootCoord_root` say that the chart's root vector `C.root a` has split
  coordinates `(0, δ_a)`, by `Chart.roots`.
- `galois_smul_eq`: the coefficient action of `σ ∈ Gal(K/F)` on the geometric Lie
  algebra is the change of coefficients along `σ`.
- `rootCoord_smul`: suppose `σ` is realized by `τ`, and `c a` are multipliers
  with `σ • C.root a = c a • C.root (t.index τ a)`. Then for every geometric
  vector `v`,
  `rootCoord C (t.index τ a) (σ • v) = σ (rootCoord C a v) · c a`.
  Write `v = C.expand (Y, z) = C.expand (Y, 0) + ∑ z a' • C.root a'`. By
  `Chart.Realizes.tangent`, `σ` maps the toral part `C.expand (Y, 0)` to another
  toral vector, whose root coordinates vanish. The change of coefficients is
  `σ`-semilinear, so `σ • v` has toral part plus
  `∑ σ(z a') · c a' • C.root (t.index τ a')`. Since `t.index τ` is injective,
  only `a' = a` contributes to the coordinate on `t.index τ a`.

## The main theorem

Let `e₀` be a basis of the rational Lie algebra over `F`
(`Module.Free.chooseBasis`). By `Lie.kernelBaseChangeBasis` (with
`Lie.kernelBaseChangeBasis_apply`), the vectors `b j = GeometricLie.extend K C.G
(e₀ j)` form a `K`-basis of the geometric Lie algebra. The geometric Lie algebra
is finite-dimensional over `K`, since `C.expand` identifies it with
`ToralPoint D K × (R → K)`. So the index set of `e₀` is finite
(`Module.Finite.finite_basis`). The character lattice is finitely generated
(`Module.Finite.exists_fin`), say by `s : Fin n → D.X`.

The finitely many tame coordinates `(f.coords (e₀ j)).1 (s l)` and
`(f.coords (e₀ j)).2 a` lie in one stage `U(ϖ_m)` (`exists_common_stage`).
Take `e = m`. It is positive and prime to the residue characteristic since `m`
is a tame index. By `coords_mem_stage`, all toral and root coordinates of all
rational vectors lie in `U(ϖ_m)`. So `val_mul_eq_int` gives the two valuation
conditions.

For the shifts, fix `τ` and a root `a`.

1. Choose `σ` realized by `τ` (`exists_realizedBy_closure`) and multipliers
   `c a' ∈ P.graded.piece (t.shift τ a')` with reduction `t.residue τ a'` and
   `σ • C.root a' = c a' • C.root (t.index τ a')` (`Chart.Realizes.multiplier`).
2. The multiplier has value exactly `t.shift τ a`. It lies in the piece, so its
   value is at least the shift (`mem_piece`). Its reduction is a unit, hence
   nonzero, so its value is not larger than the shift (`ker_reduce`). By
   `TameGrading.val_eq`, `ν (c a) = t.shift τ a`. In particular `c a ≠ 0`.
3. Some basis vector `b j` has a nonzero coordinate on the line `a`. Otherwise
   the linear form `rootCoord C a` would vanish on the basis `b`, hence
   everywhere (`Basis.ext`). This contradicts `rootCoord C a (C.root a) = 1`.
   The root coordinates of `b j` are the coordinates `(f.coords (e₀ j)).2` (by
   `vec_eq`), so they lie in `U(ϖ_m)`.
4. The vector `b j` is the extension of a rational vector, so it is fixed by `σ`
   (the defining property of `GeometricLie.extend`). Then `rootCoord_smul`
   gives
   `rootCoord C (t.index τ a) (b j) = σ (rootCoord C a (b j)) · c a`.
   The right side is nonzero.
5. Both root coordinates are nonzero elements of `U(ϖ_m)`, with values `n₁/m`
   and `n₂/m` (`stage_addValuation`). The valuation `ν` is invariant under
   `σ` (`LocalField.algebraicExtensionAddValuation_invariant`). Applying `ν` to
   the relation gives `n₂/m = n₁/m + t.shift τ a`. So
   `t.shift τ a · m = n₂ - n₁`.

The denominator `m` depends on the coordinate map `f`, through the coordinates
of the chosen basis. It does not depend on `τ`, `a`, `X` or `χ`.

## Origin

The statement isolates the discreteness used for the rational cuts of
Waldspurger, `waldspurger-endoscopie-changement-caracteristique-preprint`,
§§2.2–2.4, in the normalizer coordinates of
`waldspurger-2009-changement-integrales-ponderees`, §§1.2–1.5 (see
`FacetDenominator.md`). The proof here is the finite-basis argument described in
that page: a finite basis of the rational Lie algebra has finitely many tame
coordinates. These lie in one tame stage, and base-field linear combinations
stay there. For the shifts, the Galois invariance of the rational basis vectors
replaces a separate study of the Galois orbits of the root vectors.
