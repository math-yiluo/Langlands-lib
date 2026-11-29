# Affineness of a group with a fixed point in a faithful partial action

The module `Langlands.GroupScheme.FixedPointActionAffineness` states and proves
`FixedPointActionAffinenessStatement`. It is a version of Milne's Proposition 8.9
for partial actions: an algebraic group acting faithfully on an integral scheme with
a rational fixed point is affine.

## `FixedPointActionAffinenessStatement`

`FixedPointActionAffinenessStatement.{u}` says the following. Let `k : Type u` be an
algebraically closed field and write `S = Spec k`. Let `H` be a group scheme over
`S` whose structure morphism is smooth and quasi-compact and whose underlying space
is connected. Let `X` be a scheme over `S` that is integral, locally of finite type
and separated. Let `x : 𝟙_ (Over S) ⟶ X` be a rational point, `D` an open subset
of the underlying space of `H.X ⊗ X`, and `a : D ⟶ X` a morphism over `S`. Write
`j : D ⟶ H.X ⊗ X` for the inclusion. Assume:

1. *Fixed point.* There is `b : H.X ⟶ D` with `b ≫ j = lift (𝟙 H.X) (toUnit H.X ≫ x)`
   and `b ≫ a = toUnit H.X ≫ x`. So every pair `(h, x)` lies in `D` and is sent to
   `x`, as an identity of morphisms from `H`.
2. *Unit.* For every `T` over `S`, every `v : T ⟶ X` and every `w : T ⟶ D` with
   `w ≫ j = lift (toUnit T ≫ η[H.X]) v`, one has `w ≫ a = v`.
3. *Faithfulness near `x`.* If a rational point `g` of `H` acts as the identity on an
   open neighbourhood `V` of `x`, then `g = 1`. Precisely: for every open `V` of `X`
   containing the image of `x` and every `w : V ⟶ D` with
   `w ≫ j = lift (toUnit V ≫ g) V.ι` and `w ≫ a = V.ι`, one has `g = 1`.

Then the structure morphism of `H` is affine (`IsAffineHom H.X.hom`).

The action is only partial: `a` is defined on the open `D`. No associativity is
assumed. The proof uses neither quasi-compactness of `H` nor separatedness of `X`,
though both are hypotheses.

## Source and provenance

J. S. Milne, *Algebraic Groups* (2022 corrected reprint, source ID
`milne-2022-algebraic-groups`), Proposition 8.9, printed p.150 / PDF p.161: if an
algebraic group `G` acts faithfully on a reduced irreducible algebraic scheme `X`
over `k` with a fixed point `P ∈ X(k)`, then `G` is affine. Milne lets `G` act on
`O_P / m_P^{n+1}` and takes the intersection `H` of the kernels. By the Krull
intersection theorem `H` acts trivially near `P`, hence trivially, so `G` embeds in
some `GL(O_P / m_P^{n+1})`.
The official errata page for the 2022 reprint (snapshot of 2026-11-04,
`milne-2022-algebraic-groups-errata-2026-11-04`) has no entry for Proposition 8.9.

The statement here is derived from 8.9 and differs from it as follows:

- the action is a partial action on an open `D` containing `H × {x}`, with only the
  unit law;
- faithfulness is required only for rational points and only on neighbourhoods of
  `x`;
- `H` is smooth and connected, and `k` is algebraically closed.

## Proof

The implemented proof follows Milne's jet argument but does not build the
representations on `O_x / m_x^{n+1}`. It applies Milne's argument to the
anti-affine part of `H` instead.

1. **Anti-affine kernel.** `antiAffineQuotientExistence` gives a smooth surjective
   homomorphism `q : H → Q` onto an affine group with smooth, connected,
   anti-affine kernel `K`. The kernel is quasi-compact and quasi-separated
   (`quasiCompact_of_smooth_connected`, `fieldSeparated`).
2. **Global functions on `K × Y`.** For an affine `Y` over `k`,
   `FixedPointActionAffineness.isIso_appTop_snd` shows that the projection
   `K × Y → Y` is an isomorphism on global functions. It uses the flat base change
   pushout `Langlands.AlgebraicGeometry.FlatGlobalSectionsProduct.isPushout_appTop`
   and `IsAntiAffine K`. Consequently (`eq_of_unit_comp_eq`), two morphisms
   `K × Y → Z` into an affine `Z` agree as soon as they agree on the unit section
   `Y → K × Y`.
3. **`K` acts trivially on jets.** `comp_action_eq_of_isAntiAffine`: let `Y` be
   affine over `k`, with a point `y₀ : Spec k → Y` that is surjective on points, and
   a morphism `ι : Y → X` with `y₀ ≫ ι = x`. Then the action map `K × Y → X` is
   defined: the section `h ↦ (h, y₀)` is surjective (`surjective_lift_toUnit`, by
   base change), and its image lies in `D` by the fixed-point hypothesis. Its image
   is the point `x`, so it lands in an affine open `U`. By the unit hypothesis and
   step 2 it equals `K × Y → Y → X`. Hence every rational point `c` of `K` acts on
   `Y` as the identity.
4. **Jets of a rational point.** `exists_jets`: on an affine scheme `T` over `k` with
   a rational point, the ideal `m` of the point is maximal. Each
   `Spec (Γ(T) ⧸ m ^ (n + 1))` has a single point, carrying a rational point over the
   given one.
5. **Krull.** `eq_of_jets_eq`: two morphisms from the spectrum of a Noetherian
   domain `R` to an affine scheme that agree on every `Spec (R ⧸ I ^ (n + 1))`, for
   a proper ideal `I`, are equal. This uses `Ideal.iInf_pow_eq_bot_of_isDomain`.
   Since `X` is locally of finite type over `k`, it is locally Noetherian. An
   affine open `W` of `X` is integral and its coordinate ring is Noetherian, so
   `eq_ι_of_jets` applies steps 4 and 5 to that ring. `X` itself need not be
   quasi-compact.
6. **Faithfulness.** `comp_eq_one_of_isAntiAffine`: for a rational point `c` of `K`,
   let `g` be its image in `H`. The action of `g` is defined on the open
   `V₀ = (g, id)⁻¹(D)` containing `x`. Choose an affine open `W ∋ x` inside `V₀` that
   lies in an affine open `U` and is mapped into `U` by the action of `g`. By step 3,
   applied to the jets of step 4, the action of `g` agrees with the inclusion on
   every jet of `x` in `W`. Step 5 then makes it equal to the inclusion on `W`. The
   faithfulness hypothesis gives `g = 1`, so `c = 1`.
7. **Conclusion.** `fixedPointActionAffineness`: every rational point of `K` is the
   identity. The Jacobson property, together with the identification of closed
   points with rational points (`pointOfClosedPoint`), shows that the unit section
   of `K` is a surjective closed immersion. Smoothness over `k` makes `K` reduced,
   so this surjective closed immersion is an isomorphism and `K ≅ Spec k`. Then `q` has
   finite kernel and is finite by `isFinite_of_finite_kernel`, and `H` is affine
   over the affine `Q`.
