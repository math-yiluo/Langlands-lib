# Finitely many classes on a regular twisted norm fibre

The module `Langlands.Shimura.Unitary.HarrisClozelRegularFibreRepresentatives` (namespace
`Langlands.Shimura.HarrisClozel`) shows that the twisted classes of a regular twisted norm
fibre, and the unitary classes inside the corresponding stable class of the unitary group, are
finite in number after extension of scalars to a commutative `E`-algebra `R`, provided the
squares have finite index in the units of `K ⊗_E R`. It produces the
`ConjugacyRepresentatives` that the stable matching predicate `IsStableFibreMatching` (module
`HarrisClozelAbstractStableMatching`) quantifies over.

## Setting

`σ : SecondKindInvolution E F A` is an involution of the second kind on a central division
algebra `A` over the CM field `F`, with `E` the totally real fixed field of `σ` on `F`. For a
unit `δ ∈ Aˣ`, `a = σ.involution.twistedNorm δ = δ σ(δ)⁻¹` is its twisted norm, assumed regular
(`Fact (JacquetLanglands.IsRegular F A a)`). `L = σ.involution.normCentralizer δ` is the
centralizer of `a`, a field because `a` is regular, and `K = regularNormFixedField σ δ` is the
fixed field of the involution of `L` induced by `σ` and `δ` (the Library's
`normCentralizerInvolution`, module `Shimura/Unitary/HarrisClozelRegularNormField`); `L / K` is
quadratic. These objects and the
classification of the fibre over any commutative `E`-algebra `R` come from the Library module
`Shimura/Unitary/HarrisClozelRegularNormBaseChange`: `regularNormBaseChangeFibreEquiv σ δ R`
identifies `(K ⊗_E R)ˣ` with the points `γ` of `(R ⊗_E A)ˣ` of twisted norm `1 ⊗ a`, by
`k ↦ k · (1 ⊗ δ)`, and `isTwistedConjugate_regularNormBaseChangeFibre_iff` says that two such
points are twisted conjugate exactly when the quotient of their parameters is a norm from
`L ⊗_K (K ⊗_E R)`.

Throughout, `θ = (σ.involution.baseChange R).inverseUnits`, the automorphism `y ↦ σ(y)⁻¹` of
`(R ⊗_E A)ˣ`, and `p = 1 ⊗ a`; the fibre is `twistedNormFibre θ p = {y | y θ(y) = p}` and the
stable set is `conjugateStableSet (σ.involution.baseChange R).unitary.subtype p`, the points of
the unitary group of `R ⊗_E A` that are conjugate to `p` in `(R ⊗_E A)ˣ`.

## Group-theoretic results

For a group `G` with an endomorphism `θ` and a set `X ⊆ G`:

- `nonempty_conjugacyRepresentatives_of_classMap Φ hΦ`: if `Φ : X → Q`, with `Q` finite, takes
  equal values at two points exactly when they are `θ`-conjugate, then
  `ConjugacyRepresentatives θ X` is nonempty.
- `finite_quotient_of_subgroup_le h`: if `S ≤ N` are subgroups and `G ⧸ S` is finite, so is
  `G ⧸ N`.
- `twistConj_mul_twist hθ c y`: for involutive `θ`,
  `(c⁻¹ y θ(c)) θ(c⁻¹ y θ(c)) = c⁻¹ (y θ(y)) c`.
- `nonempty_stableRepresentatives_of_fibreClassMap`: let `θ` be involutive, `p` a `θ`-fixed
  point, `j : H →* G` injective with image the `θ`-fixed points, and `e₀` a point with
  `e₀ θ(e₀) = p` that commutes with `θ(d)` for every `d` commuting with `p`. If a map
  `Ψ` from the fibre `twistedNormFibre θ p` to a finite type takes equal values exactly on
  `θ`-conjugate points, then `ConjugacyRepresentatives (MonoidHom.id H) (conjugateStableSet j p)`
  is nonempty.

  The proof sends `u` with `j u = g⁻¹ p g` to `Ψ(g θ(g)⁻¹ e₀)`: the element `g θ(g)⁻¹` commutes
  with `p` (the Library's `commute_mul_inv_twist_of_conj`, module
  `HarrisClozelPlaceFibreCentralizers`) and satisfies `θ(g θ(g)⁻¹) = (g θ(g)⁻¹)⁻¹`, so
  `g θ(g)⁻¹ e₀` lies on the fibre. If `c⁻¹ (g θ(g)⁻¹ e₀) θ(c) = g' θ(g')⁻¹ e₀`, then `c`
  commutes with `p` (by `twistConj_mul_twist`), so `e₀` commutes with `θ(c)`,
  `c⁻¹ g θ(g)⁻¹ θ(c) = g' θ(g')⁻¹`, and `g⁻¹ c g'` is `θ`-fixed and conjugates `u` to `u'`. Conversely, if
  `v⁻¹ u v = u'` with `v ∈ H`, then `c = g (j v) g'⁻¹` commutes with `p` and twisted-conjugates
  the first fibre point to the second.

## Results on the regular fibre

- `regularNormTensorNormRange σ δ R`: the subgroup of `(K ⊗_E R)ˣ` of norms from
  `L ⊗_K (K ⊗_E R)` (the range of the Library's `tensorNormUnits`, module
  `Algebra/TensorNorm`).
- `sq_range_le_regularNormTensorNormRange σ δ R`: the squares of `(K ⊗_E R)ˣ` are such norms
  (the norm of a scalar `s` is `s ^ [L : K] = s²`, the Library's `tensorNormUnits_scalar`).
- `finite_quotient_regularNormTensorNormRange σ δ R`: if the squares have finite index in
  `(K ⊗_E R)ˣ`, so have the norms.
- `regularFibreClass σ δ R y`: the coset modulo norms of the parameter `k` with
  `y = k · (1 ⊗ δ)` of a fibre point `y`.
- `regularFibreClass_eq_iff σ δ R y y'`: two fibre points have the same class exactly when they
  are `θ`-conjugate in `(R ⊗_E A)ˣ`.
- `nonempty_fibreRepresentatives_baseChange σ δ R`: if the squares have finite index in
  `(K ⊗_E R)ˣ`, then `ConjugacyRepresentatives θ (twistedNormFibre θ p)` is nonempty.
- `commute_of_commute_regularNorm_baseChange σ δ R x y hx hy`: units of `R ⊗_E A` commuting
  with `p` commute with each other (from the Library's `commute_of_commute_extendUnit` and
  `commute_of_commute_regular`).
- `commute_baseChangeUnit_inverseUnits σ δ R ha d hd`: for unitary `a`, `1 ⊗ δ` commutes with
  `θ(d)` for every `d` commuting with `p` (the Library's
  `AlgebraInvolution.twistLinear_eq_apply_of_norm_mem_unitary`).
- `nonempty_stableRepresentatives_baseChange σ δ R ha`: for unitary `a`
  (`ha : σ.involution.twistedNorm δ ∈ σ.involution.unitary`) and squares of finite index in
  `(K ⊗_E R)ˣ`, the type
  `ConjugacyRepresentatives (MonoidHom.id U_R) (conjugateStableSet U_R.subtype p)` is nonempty,
  where `U_R = (σ.involution.baseChange R).unitary`. It applies
  `nonempty_stableRepresentatives_of_fibreClassMap` with `e₀ = 1 ⊗ δ` and
  `Ψ = regularFibreClass σ δ R`.

The finite-index hypothesis is stated as an instance argument
`[Finite ((K ⊗_E R)ˣ ⧸ (powMonoidHom 2).range)]`; the module does not verify it for any
particular `R`.

## Origin

Clozel compares, place by place, sums of twisted orbital integrals over the twisted classes in
a regular fibre of the norm map on the units of the division algebra with sums of orbital
integrals over the classes in the corresponding stable class of the unitary group (Clozel 1991,
Section 4.3, printed p. 122 onwards; association (4.15)(i), Section 4.4, printed p. 125).
These sums are finite because each set of classes injects into a quotient of the
units of a quadratic tensor algebra by norms. The module derives this finiteness, and the existence of finite sets of
representatives, from the Library's parametrization of the regular fibre; the derivation is
internal and not stated separately by Clozel.
