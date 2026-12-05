# Howe finiteness for characteristic conic vanishing under a large subgroup of units

The module `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicConicFinitenessStatement`
defines the assertion `SubgroupCharacteristicConicFiniteness Γ F`, the Library's
`CharacteristicConicFiniteness F` (module
`Langlands.HarmonicAnalysis.UnitConjugation.CharacteristicHoweRestriction`) for distributions
invariant under conjugation by a subgroup `Γ` of the units, and states, as the proposition
`Langlands.HarmonicAnalysis.LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.{u, v}`,
that it holds for every open subgroup of finite index containing the commutator subgroup. The
statement is **not** proved here. The module proves that for `Γ = ⊤` the assertion is
`CharacteristicConicFiniteness F`, so that the statement implies the conic finiteness component
of the Library's `LocalAlgebraCharacteristicHoweDataStatement`.

## Definitions

Let `A` be a topological ring, `Γ : Subgroup Aˣ`, `L` a compact open additive subgroup of `A`
and `B ⊆ A`.

- `subgroupVanishingOnLatticeCosets Γ L hLo hLc B`: the distributions invariant under
  conjugation by `Γ` (`IsSubgroupConjugationInvariant`, module
  `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution`) that vanish at the
  indicator `latticeCosetTest L hLo hLc x` of the coset `x + L` for every `x ∈ B`
  (`mem_subgroupVanishingOnLatticeCosets`). For `Γ = ⊤` it is the Library's
  `vanishingOnLatticeCosets L hLo hLc B` (`subgroupVanishingOnLatticeCosets_top`).
- `SubgroupCharacteristicConicFiniteness Γ F`, for a normed ring `A` that is a
  finite-dimensional normed algebra over a nontrivially normed field `F`: there is `δ > 0` such
  that every compact open additive subgroup `L` of `A` lies in a compact open additive subgroup
  `M` with the following property. For every `b > 0`, with
  `B = {x | b < ‖x‖ ∧ x ∉ characteristicCone F δ}`, the image of
  `subgroupVanishingOnLatticeCosets Γ M hMo hMc B` under `restrictToLatticeTests M` (restriction
  of linear forms to the `M`-invariant test functions) is finite-dimensional. The cone
  `characteristicCone F δ = {x | characteristicSize F x < δ ‖x‖}` is the Library's open cone
  around the nilpotent elements, `characteristicSize F x` measuring the coefficients of the
  characteristic polynomial of left multiplication by `x`.
- `subgroupCharacteristicConicFiniteness_top_iff`: for `Γ = ⊤` the assertion is
  `CharacteristicConicFiniteness F`.

## Statement

`LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.{u, v}` quantifies over a
nonarchimedean local field `F : Type u` of characteristic zero, given the normed field structure
`LocalGalois.localNormedField F`, and over `A : Type v` with `[NormedRing A] [NormedAlgebra F A]
[FiniteDimensional F A] [IsSemisimpleRing A] [IsUltrametricDist A]`, the binders of the Library's
`LocalAlgebraCharacteristicHoweDataStatement`; then over `Γ : Subgroup Aˣ` with
`IsOpen (Γ : Set Aˣ)`, `Γ.FiniteIndex` and `commutator Aˣ ≤ Γ`, the topology on `Aˣ` being
Mathlib's topology on the units of a topological monoid. The claim is
`SubgroupCharacteristicConicFiniteness Γ F`.

As for `LieAlgebraSubgroupFourierRegularityStatement`, the openness and finite index of `Γ` are
not used by the derivation below; they hold for the subgroups to which the statement is applied
(units of a centralizer algebra in `GL_n(F)` with determinant in an open subgroup of finite index
of `Fˣ`).

`LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.characteristicConicFiniteness`: the
statement implies `CharacteristicConicFiniteness F` for every such `A`, by `Γ = ⊤`.

## Source and derivation

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, source ID
`harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page + 15),
Part II, "An extension of Howe's theorem", for the group `G` of rational points of a connected
reductive group with Lie algebra `g`, `N` the nilpotent elements of `g` and `S` its unit sphere:

- §11.1, printed pp. 58–59: the norm `|X|` on `g` is the one of §2, printed pp. 13–14: `G` and
  `g` are realized inside `M_m(Ω)` for some `m` and `|X| = max |X_ij|` is the largest absolute
  value of a matrix coefficient. For a lattice `L`, a neighbourhood `V` of `N ∩ S` in `S` and
  `t > 0`, `J(V, t, L)` is the space of `G`-invariant distributions `T` on `g` with
  `T(f_X) = 0` whenever `|X| ≥ t` and `X ∉ ΩV`, `f_X` the indicator of `X + L` and `ΩV` the
  set of scalar multiples of elements of `V`. Theorem 11.1
  (Theorem 16): under the averaging condition `C(V, t, L)`, `dim j_L J(V, t, L) < ∞`, `j_L`
  being restriction to `C_c(g/L)`. By the remarks after Lemma 11.2 (p. 59),
  `J(V, t, L) ⊆ J(V, t', L)` and `C(V, t, L)` implies `C(V, t', L)` for `t' ≥ t`.
- §11.3, printed pp. 61–62: the condition `C(L)` and Lemma 11.9 (Lemma 28): `C(L)` implies
  `C(V, t, L)` for some `V` and `t`.
- §13, printed pp. 63–70, Theorem 13.1: `C(L)` holds for every well adapted lattice `L`; by
  Remark 10.7, printed p. 58, multiplying a well adapted lattice by a scalar gives a well adapted
  lattice, so well adapted lattices containing any given lattice exist.

The conic form follows from these results as below, written for a connected reductive `G` whose
Lie algebra is `A` (with `Ω = F`), whose nilpotent elements are the nilpotent elements of `A`, and
for `G`-invariant distributions. The two norms differ: `|·|` is Harish-Chandra's and `‖·‖` is
the norm of `A` in the Lean statement. Both are continuous on the finite-dimensional space `A`,
and the Lean ball `{X | ‖X‖ ≤ b}` is compact.

1. Fix one well adapted lattice `M₀`. Theorem 13.1 gives `C(M₀)`, and Lemma 11.9 then gives a
   neighbourhood `V` of `N ∩ S` in `S` and `t₀ > 0` with `C(V, t₀, M₀)`.
2. Choice of `δ`. `characteristicSize F` is continuous, homogeneous of degree one
   (`characteristicSize_smul`: `characteristicSize F (c • X) = ‖c‖₊ * characteristicSize F X`,
   and likewise `‖c • X‖ = ‖c‖ * ‖X‖`), and vanishes exactly at the nilpotent elements
   (`characteristicSize_eq_zero_iff`). So `characteristicSize F X / ‖X‖` is unchanged under
   nonzero scalars. The set `S` is compact, so
   the compact set of points of `S` outside the interior of `V` contains no nilpotent element.
   The quotient `characteristicSize F X / ‖X‖` therefore has a positive lower bound `δ` there
   (any `δ > 0` if that set is empty). Let `X ≠ 0` lie in `characteristicCone F δ` (`0` never does).
   Choose `c ∈ Fˣ` with `|cX| = 1` (§11.1, p. 58). Then `cX` lies in `S` and, by homogeneity,
   in the cone, hence in `V`, so `X ∈ ΩV`. Thus `characteristicCone F δ ⊆ ΩV`.
3. Given a compact open subgroup `L`, choose `c = ϖ^(-k)` (`ϖ` a uniformizer) with
   `L ⊆ M := c M₀`. This is possible because the open sets `ϖ^(-k) M₀` increase and cover `A`.
   Multiplication by `c` commutes with conjugation, sends the indicator of `X + M₀` to that of
   `cX + M`, sends `g(t')` to `g(|c| t')` and preserves `ΩV`. So `C(V, t₀, M₀)` gives
   `C(V, |c| t₀, M)` with the same `V`. In this way a single `δ` serves every `L`.
4. Given `b > 0`, choose `r ≥ |c| t₀` with `r > max {|X| : ‖X‖ ≤ b}`. If `|X| ≥ r` then
   `‖X‖ > b`. If moreover `X ∉ ΩV`, then `X ∉ characteristicCone F δ` by step 2. Hence every
   `G`-invariant distribution that vanishes at the indicators of the cosets `x + M` with
   `b < ‖x‖` and `x ∉ characteristicCone F δ` lies in `J(V, r, M)`. By monotonicity
   `C(V, r, M)` holds, and Theorem 11.1 makes `j_M J(V, r, M)` finite-dimensional. The
   restriction image in the statement is a subspace of it.

For `Γ = Aˣ` the assertion is the Library's `CharacteristicConicFiniteness`. For semisimple `A`
it is the conic component of `localAlgebraCharacteristicHoweData` (module
`Langlands.BaseChange.TwistedCharacter.LocalAlgebraCharacteristicHowe`). That proof obtains,
through `semisimpleIdempotentOrder`, a compact open order `R ⊆ A`, stable under the integers of
`F`, that contains for every left ideal `J` of `A` an idempotent `e` with `J = A e`. It then
applies the conditional lemma `characteristicConicFinitenessFromOrder` to `R`, using this
property of `R`; that lemma adapts Theorem 11.1, Lemma 11.9 and §13 to the filtration of `R` by
powers of a scalar.

For general `Γ` the statement is Harish-Chandra's extension of Howe's theorem for the connected
reductive group `G' = SL₁(A) × Z(A)ˣ` over `F`, whose Lie algebra is identified with `A` (the
reduced-trace-zero part plus the centre; `F` has characteristic zero) and whose rational points act on `A` by conjugation through
`SL₁(A)(F) = [Aˣ, Aˣ]`. This equality is the theorem of Nakayama and Matsushima for division
algebras, extended to matrix algebras over them with the Dieudonné determinant (Platonov and
Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press, 1994, source ID
`platonov-rapinchuk-1994-algebraic-groups-number-theory`, §1.4.3, printed pp. 30–31, and §1.5.2,
printed pp. 39–40); the central factor `Z(A)ˣ` acts trivially. A `Γ`-invariant distribution is
therefore `G'(F)`-invariant, the nilpotent elements of `A` are those of the Lie algebra of `G'`,
and steps 1–4 for `G = G'` place the `Γ`-invariant distributions of the statement in
Harish-Chandra's `J(V, r, M)` for `G'`.

The statement is what the Howe step of semisimple descent needs for the open subgroups
`det⁻¹(N)` of `GL_n(F)` (`N` open of finite index in `Fˣ`): the descended distributions on the
centralizer algebra `S` of a semisimple element are invariant under the units of `S` with
determinant in `N`, an open subgroup of finite index of `Sˣ` containing `[Sˣ, Sˣ]`.

## Not stated here

Howe's theorem for compactly supported orbits (Theorem 12.1) in its original form, the unit
characteristic sublevel component of `LocalAlgebraCharacteristicHoweDataStatement` (which
concerns sets, not distributions, and does not depend on `Γ`), and anything in positive
characteristic.
