# Enriques–Severi–Zariski vanishing of `H¹(X, L⁻ᵐ)`

This module proves `Langlands.AlgebraicGeometry.Picard.AmpleInverseFirstCohomologyVanishingStatement`
as the theorem `Langlands.AlgebraicGeometry.Picard.ampleInverseFirstCohomologyVanishing`:

> Let `K` be an algebraically closed field, `f : X ⟶ Spec K` smooth of relative dimension
> `d + 2` and proper, with `X` connected, and `L` an ample line bundle on `X`. Then there is
> `m₀` such that `(relativeCohomology f 1).obj (tensorPow L.inverse.obj m)`, i.e.
> `H¹(X, L⁻ᵐ)`, is zero for all `m ≥ m₀`.

This is the case `F = 𝒪_X` of the Stacks Project, Lemma 33.48.2 (tag 0FD8, in Section 33.48
"Enriques-Severi-Zariski", tag 0FVD): closed points of `X` have regular local rings of
dimension `d + 2 ≥ 2`, hence of depth at least two.

The Stacks proof reduces, by a closed immersion `X → Pⁿ_k` with `𝒪(1)` restricting to a power
of `L` (and by base change to an infinite field), to the case `X = Pⁿ_k`, `L = 𝒪(1)`. There it
multiplies by a section `s` of `𝒪(1)` that is a nonzerodivisor on `F`; the cokernel has depth
at least one at closed points, so its twists by `m ≪ 0` have no global sections
(Lemma 33.48.1), and the long exact cohomology sequence shows that `dim H¹(Pⁿ_k, F(m))` is
constant, say `N`, for `m ≤ m₀`. A dimension count then gives, for large `d`, a section `s'`
of `𝒪(d)` that does not vanish at any associated point of `F` and whose multiplication maps
`H¹(F(m − d)) → H¹(F(m))` vanish for `m ≤ m₀`; the argument used for `s` shows that these maps
are also injective for `m ≪ 0`, so `N = 0`.

The proof here works on `X` itself, without a projective embedding. It also multiplies classes
in `H¹(X, L⁻ᵏ)` by sections of powers of `L`, written as contractions `L⁻⁽ᵃ⁺ᵏ⁾ → L⁻ᵏ`.
Exactness of the Koszul complex of two sections whose local equations are relatively prime in
the factorial local rings of `X`, together with `Γ(X, L⁻ᵏ) = 0` for `k > 0`, shows that a class
killed by both contractions is zero; this supplies injective maps on kernels of contractions.
These are fed into a pencil lemma (`ShiftedPencil.eventually_subsingleton`) for commuting maps
`A k, B k : U (k + a) → U k` with `A k` and every `B k − c • A k` eventually injective. Its
proof compares dimensions: injectivity of `A k` makes `dim U k` nonincreasing along the shift
`a > 0`, so these dimensions stabilize along each residue class modulo `a`, and the injective
maps `A k` become isomorphisms. The resulting endomorphisms `(A k)⁻¹ ∘ B k` have only finitely
many eigenvalues across the stabilized system, and an eigenvalue over the algebraically closed
field `K` on a nonzero space would contradict the injectivity of some `B k − c • A k`. The lemma
is applied twice: first to the kernels of contraction by a section `h`, which gives eventual
injectivity of contraction by `h` on `H¹`, and then to the full spaces `H¹(X, L⁻ᵏ)`, which
gives their vanishing in high degrees.

## Notation and supporting modules

Write `P = L.inverse.obj`, `Pᵏ = tensorPow P k` and `Vₖ = H¹(X, Pᵏ)`, a `K`-vector space.

- `Langlands.LinearAlgebra.ShiftedPencilVanishing`: the eigenvalue lemma
  `ShiftedPencil.eventually_subsingleton` for commuting families `A k, B k : U (k + a) → U k`
  of maps between finite-dimensional spaces over an algebraically closed field.
- `Langlands.AlgebraicGeometry.Modules.PowerContraction`: a morphism `g : Pᵃ ⟶ 𝒪_X` gives
  contractions `contractTo g n m : Pⁿ ⟶ Pᵐ` (`n = a + m`), which commute with each other and
  are linear in `g`.
- `Langlands.AlgebraicGeometry.Modules.PowerContractionKoszul`: if the local equations of
  `g` and `g'` are relatively prime in factorial stalks and `Γ(X, Pᵏ) = 0`, a class of
  `H¹(X, Pⁿ)` killed by both contractions is zero.
- `Langlands.AlgebraicGeometry.Modules.PowerContractionLocus`: the nonvanishing locus
  `nonvanishing g` of `g : Pᵃ ⟶ 𝒪_X`; relative primality from nonvanishing at points of
  coheight one (`isRelPrime_germ_coeff`), finiteness of the exceptional points
  (`finite_exceptional`), and nonvanishing of members of a pencil
  (`mem_nonvanishing_sub_of_not_mem`, `mem_nonvanishing_sub_of_specializes`).
- `Langlands.AlgebraicGeometry.Picard.InverseSectionContraction`: a section `s` of `Lⁿ` as a
  map `L⁻ⁿ ⟶ 𝒪_X` whose nonvanishing locus is the generation locus `X_s`, and
  `inverse_tensorPow_globalSections_eq_zero`: `Γ(X, L⁻ᵏ) = 0` for `k > 0` on an integral,
  nonaffine scheme whose nonzero global functions are units.
- `Langlands.AlgebraicGeometry.Modules.PowerContractionPencil`: the contractions `contractH1`
  on `H¹`, `eventually_injective_contractH1` and `eventually_subsingleton_H1`.

## Sections as contractions

In the namespace `Langlands.AlgebraicGeometry.Picard.AmpleInverseFirstCohomologyVanishing`:

- `exists_isFrameOn_inverse`: `L⁻¹` has a frame around every point.
- `sectionContraction L s : L⁻ⁿ ⟶ 𝒪_X` for `s : L.powSections n` is
  `pairingContraction` with the pairing `tensorPowInverseIso : Lⁿ ⊗ L⁻ⁿ ≅ 𝒪_X`, and
  `nonvanishing_sectionContraction` shows that its nonvanishing locus is `L.sectionOpen s`.
- `exists_common_degree`: sections `s₀`, `s₁` of positive degrees `n₀`, `n₁` give maps
  `g₀, g₁ : L⁻ᵃ ⟶ 𝒪_X` of the common degree `a = n₀ n₁ > 0` with nonvanishing loci `X_{s₀}`
  and `X_{s₁}` (raise `s₀` to the power `n₁` and `s₁` to the power `n₀` with
  `multiplySectionDegree`, which keeps the generation loci by
  `sectionOpen_multiplySectionDegree`).
- `scalarsFromBase_eq_zero_or_isUnit`: over a field, the image of a scalar in `Γ(X, 𝒪_X)` is
  zero or a unit.
- `exists_closed_specialization`: in a quasi-compact scheme every point specializes to a
  closed point (`IsClosed.exists_closed_singleton` applied to the closure of the point).

## The abstract argument

The section `Main` assumes: `K` algebraically closed, `X` integral and Noetherian, every
`Vₖ` finite-dimensional, every closed point of coheight at least two (`hcl`), `L` ample,
factorial stalks (`hUFD`), and `Γ(X, Pᵏ) = 0` for `k > 0` (`hH0`, stated with
`relativeGlobalSections f`). Points of `X` are ordered by generization (`x ≤ y` when `y ⤳ x`),
so `Order.coheight` of a point is the dimension of its local ring.

`eventually_injective`: if `h : Pᵇ ⟶ 𝒪_X` has nonempty nonvanishing locus, then the
contraction by `h`, `V_{k+b} → Vₖ`, is injective for large `k`.

Proof. The set `E` of points of coheight one outside the nonvanishing locus of `h` is finite
(`finite_exceptional`). Choose for every point `ζ` a closed point `z ζ` with `ζ ⤳ z ζ`; the
set `Z = z(E)` is a finite union of closed points, hence closed, and disjoint from `E` because
closed points have coheight at least two. Ampleness gives (`ampleFiniteSetSection_apply`) a
section `s₀` with `E ∪ Z ⊆ X_{s₀}` and a section `s₁` with `E ⊆ X_{s₁} ⊆ X ∖ Z`; let
`g₀, g₁ : Pᵃ ⟶ 𝒪_X` be the corresponding maps of a common degree `a > 0`. Every point of `E` is
in the nonvanishing locus of `g₀`, and of every `g₁ − c • g₀` (`c ∈ K`): for `ζ ∈ E`, `g₁` is
nonzero at `ζ` and zero at `z ζ`, while `g₀` is nonzero at `z ζ`, and the image of `c` in
`Γ(X, 𝒪_X)` is zero or a unit (`mem_nonvanishing_sub_of_specializes`). Hence
(`isRelPrime_germ_coeff`) the local equations of `g₀` and of each `g₁ − c • g₀` are relatively
prime to those of `h` at every point, and `eventually_injective_contractH1` concludes.

`eventually_subsingleton`: under the same hypotheses, `Vₘ` is zero for all large `m`.

Proof. Take a closed point `y` (`IsClosed.exists_closed_singleton`). Its coheight is at least
two, so it is not maximal and there is a point `x ≠ y`. By `ampleSectionOpenBasis_apply` there
is a section `s₀` with `x ∈ X_{s₀} ⊆ X ∖ {y}`, and by ampleness a section `s₁` with
`y ∈ X_{s₁}`; let `h₀, h₁ : Pᵇ ⟶ 𝒪_X` be the corresponding maps of a common degree `b > 0`.
Then `h₀` is nonzero at `x`, and every `h₁ − c • h₀` is nonzero at `y`, because `h₁` is
nonzero and `h₀` zero there (`mem_nonvanishing_sub_of_not_mem`). By `eventually_injective`
the contractions by `h₀` and by every `h₁ − c • h₀` are injective in high degrees, and
`eventually_subsingleton_H1` gives `Vₘ = 0` for large `m`.

## The hypotheses for smooth proper connected `X`

`ampleInverseFirstCohomologyVanishing` checks the hypotheses of `eventually_subsingleton`:

- `f` is smooth (`SmoothOfRelativeDimension.smooth`), hence locally of finite type, so `X` is
  locally Noetherian (`LocallyOfFiniteType.isLocallyNoetherian`); `X` is integral, being smooth
  over a field and connected (`CharacterLatticeProof.isIntegral_of_smooth`); `X` is
  quasi-compact because `f` is proper, hence Noetherian.
- Nonzero global functions are units: `f.appTop` is an isomorphism
  (`isIso_appTop_of_proper_connected_reduced`), so `Γ(X, 𝒪_X)` is isomorphic to `K` via
  `Scheme.ΓSpecIso`.
- Closed points have coheight `d + 2 ≥ 2`: the local ring at a closed point has Krull dimension
  `d + 2` (`fieldSmoothClosedPointStalkDimension`), and this dimension is the coheight of the
  point (`ringKrullDim_stalk_eq_coheight`).
- `X` is not affine: if it were, every point would correspond to a prime ideal of the field
  `Γ(X, 𝒪_X)`, which has only the zero ideal, so `X` would have a single point; that point
  would be closed of coheight zero.
- Stalks are factorial (`smoothAlgClosedFactorialStalks`), and `Γ(X, L⁻ᵏ) = 0` for `k > 0`
  by `inverse_tensorPow_globalSections_eq_zero`.
- Each `Vₖ` is finite-dimensional by `smoothProperLineBundleFiniteCohomology` applied to the
  line bundle `L⁻ᵏ` (`tensorPow_isLocallyFreeRankOne`).

Finally a subsingleton module is a zero object of `ModuleCat K`
(`ModuleCat.isZero_iff_subsingleton`).
