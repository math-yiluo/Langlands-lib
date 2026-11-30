# The inputs of the ℓ-adic Grothendieck–Ogg–Shafarevich formula

The module `Langlands.Correspondence.Laumon.AdicEulerPoincareInputs`, namespace
`Langlands.Henniart.Laumon`, splits `AdicEulerPoincareStatement` (module
`Langlands.Correspondence.Laumon.EulerPoincare`) into inputs. Three of them are already stated
in `EulerPoincare`: `TorsionEulerPoincareStatement`, `LocalTermsStatement` and
`ZeroExtensionLocalTermsStatement`. This module states the other two and states that the five
inputs imply the whole formula. It states propositions and proves nothing.

The formula is Laumon's Théorème (2.2.1.2) (Laumon 1987, p. 156). Laumon refers to Raynaud's
Bourbaki exposé and to SGA 5, Exp. X, §7 for it. Raynaud proves it for constructible sheaves of
modules over a finite ring annihilated by a power of `ℓ` (Raynaud 1965, §3, Théorème 1, p. 133).
The new inputs record the two steps from that finite coefficient formula to Laumon's ℓ-adic
formula. The first is the passage from `ℚ̄_ℓ`-coefficients to finite coefficients for a lisse
sheaf. The second is the passage from a lisse sheaf on an open to a constructible complex on
the whole curve.

Throughout, `k` is a finite field, `ℓ ≠ char k` a prime and `X` a smooth integral curve over
`k`. In Lean, `X : Over (Spec k)` has `SmoothOfRelativeDimension 1`, `LocallyOfFiniteType`,
`IsSeparated`, `QuasiCompact` and `IsIntegral`, the hypotheses of `LocalTermsStatement`. `U` is a
nonempty open of `X`, `j : U → X` the inclusion, and `E = ℚ̄_ℓ` the coefficient field
`PadicAlgCl ℓ` of the Weil realization. The definitions are those of `EulerPoincare`, in Laumon's
notation:

- the rank `rank F` (`lisseRank`) and the Swan conductors `sw_z(F)` (`completionSwan`,
  `lissePointSwan`) of a lisse sheaf `F`;
- the generic rank `r(K)`, the stalk rank `r_z(K)` (`stalkRank`), the Swan term `s_z(K)` and the
  total conductor `a_z(K)` (`totalConductor`) of a constructible complex `K`;
- the compact-support Euler characteristic `χ_c(X_k̄, K)` (`compactEulerCharacteristic`);
- the finite coefficient analogues `torsionGenericRank`, `torsionCompletionSwan` and
  `torsionCompactEulerCharacteristic`.

## The statements

| Declaration | Content | Source |
| --- | --- | --- |
| `LisseTorsionModelStatement` | a lisse sheaf `F` on `U` has a finite locally constant model `F₀` with coefficients in a finite field `Λ` of characteristic `ℓ`, with the same rank, `χ_c` and Swan conductors as `F`; and `χ_c(U_k̄, Λ) = χ_c(U_k̄, ℚ̄_ℓ)` for such `Λ` | Raynaud 1965, §4, remark (a), p. 135, and the reduction modulo `ℓ` of ℓ-adic cohomology, p. 136; derived, see below |
| `CurveLocalizationEulerCharacteristicStatement` | the complement of `U` is a finite set of closed points, with `χ_c(X_k̄, ℚ̄_ℓ) = χ_c(U_k̄, ℚ̄_ℓ) + Σ_{z ∉ U} deg(z)`; generic ranks do not change under restriction to `U`; the cohomology sheaves of a constructible complex `K` are lisse on some nonempty open, and `χ_c(X_k̄, K)` decomposes along any such open | Raynaud 1965, §3, the relative cohomology sequence, p. 133, and §4, additivity and the case of punctual sheaves, p. 136; Laumon 1987, (2.2.1), p. 155 |
| `AdicEulerPoincareReductionStatement` | `TorsionEulerPoincareStatement`, `LocalTermsStatement`, `ZeroExtensionLocalTermsStatement` and the two statements above imply `AdicEulerPoincareStatement` | Laumon 1987, Théorème (2.2.1.2), p. 156 |

All three are `Prop`-valued definitions in one universe `u`, the universe of `k` and of the
curve. The finite coefficient fields `Λ` live in `Type (u + 1)`, as in
`TorsionEulerPoincareStatement`. `TorsionEulerPoincareStatement` and `AdicEulerPoincareStatement`
assume `X` proper over `k`. The two new statements do not: they hold for every smooth integral
curve with the hypotheses above, and a proper smooth integral curve is one of them.

## The finite coefficient model

`LisseTorsionModelStatement` has two clauses. First, for every lisse sheaf `F` on `U` there
are a finite field `Λ` with `ringChar Λ = ℓ` and a sheaf `F₀` of `Λ`-modules on the small étale
site of `U` with the following properties:

- `F₀` is finite locally constant (`Scheme.IsFiniteLocallyConstantSheaf`);
- `torsionGenericRank Λ U F₀ = lisseRank ℓ U F`;
- `χ_c(U_k̄, F₀) = χ_c(U_k̄, F)`;
- `torsionCompletionSwan Λ F₀ D = completionSwan U ℓ F D` for every point `z` of `X` and every
  `PointCompletionChoice` at `z`, with `D` its completion datum.

Second, for every finite field `Λ` of characteristic `ℓ`, the constant sheaf `Λ_U` has
`χ_c(U_k̄, Λ_U) = χ_c(U_k̄, ℚ̄_ℓ)`.

Neither clause is a numbered statement of the sources. They state the passage from Raynaud's
finite coefficient formula to Laumon's ℓ-adic formula, which goes as follows. A lisse sheaf `F`
on `U` comes from a continuous representation of the fundamental group of `U` on a
finite-dimensional `ℚ̄_ℓ`-vector space. The group is compact, so the representation is defined
over a finite extension `E'` of `ℚ_ℓ` and stabilizes a lattice `T` over the ring of integers
`𝒪` of `E'`. Let `𝔪` be the maximal ideal of `𝒪` and `Λ = 𝒪/𝔪` the residue field. The model is
`F₀ = T/𝔪T`, of the same rank as `F`.

- **Euler characteristics.** `RΓ_c(U_k̄, T)` is a perfect complex of `𝒪`-modules,
  `RΓ_c(U_k̄, T) ⊗_𝒪 E'` computes the cohomology of `F` and `RΓ_c(U_k̄, T) ⊗^L_𝒪 Λ` that of
  `T/𝔪T`. So both Euler characteristics are the Euler characteristic of the perfect complex. With
  `T = 𝒪` the same argument gives the second clause.
- **Swan conductors.** The upper ramification groups `G^v`, `v > 0`, are pro-`p` with
  `p = char k ≠ ℓ`, and act on `T` through a finite quotient of order prime to `ℓ`. Averaging
  over that quotient shows that taking `G^v`-invariants commutes with reduction modulo `𝔪`:
  `dim_Λ (T/𝔪T)^{G^v} = dim_{E'} (T ⊗ E')^{G^v}`. Both Swan conductors are
  `∫_0^∞ codim V^{G^v} dv` (`torsionCompletionSwan` writes this integral out), so they agree.

Raynaud uses the same comparison. Two free `ℤ_ℓ`-modules with the same character have the same
reduction modulo `ℓ` in the Grothendieck group (§4, remark (a), p. 135). His formula (3) follows
from formula (4) for ℓ-adic cohomology by reduction modulo `ℓ` (p. 136).

## The localization on a curve

`CurveLocalizationEulerCharacteristicStatement` has three clauses.

1. For a nonempty open `U`, the set of points `z ∈ X.finitePoints` with `z ∉ U` is finite, and
   `χ_c(X_k̄, ℚ̄_ℓ) = χ_c(U_k̄, ℚ̄_ℓ) + Σ_{z ∉ U} deg(z)`, with `deg(z) = X.hom.degreeOver z` the
   degree of the residue field of `z` over `k`.
2. For an `ℓ`-adic sheaf `G` on `X`, the generic geometric stalk of the restriction
   `(U.ι)^*ᵃ[ℓ] G` (at a geometric generic point of `U`) has the same dimension as that of `G`
   (at a geometric generic point of `X`).
3. For a constructible complex `K` on `X`, there is a nonempty open `U` on which every
   cohomology sheaf `𝓗^i K` (`curveCohomologySheaf`) is lisse. For every such `U`,
   `χ_c(X_k̄, K) = Σ_i (−1)^i χ_c(X_k̄, j_! j^* 𝓗^i K) + Σ_{z ∉ U} deg(z) · r_z(K)`, where
   `j_! j^* 𝓗^i K` is `zeroExtendedLisse` of the lisse restriction.

These are the standard dévissage of Euler characteristics on a curve. The complement of a
nonempty open of an irreducible curve of finite type over `k` is a proper closed subset, hence a
finite set of closed points `z`. For a closed point `z`, `z ⊗_k k̄` is `deg(z)` points.
`χ_c(X_k̄, −)` is additive on distinguished triangles. The truncation triangles of `K` give
`χ_c(X_k̄, K) = Σ_i (−1)^i χ_c(X_k̄, 𝓗^i K)`. The open–closed sequence
`0 → j_! j^* G → G → i_* i^* G → 0`, with `i` the inclusion of the complement of `U`, gives
`χ_c(X_k̄, G) = χ_c(X_k̄, j_! j^* G) + Σ_{z ∉ U} deg(z) · dim G_z̄`. Taking `G = 𝓗^i K` and
summing over `i` gives the formula of the third clause. Taking `K = ℚ̄_ℓ` gives the first, since
`χ_c(X_k̄, j_! ℚ̄_ℓ) = χ_c(U_k̄, ℚ̄_ℓ)`. Two geometric generic points of `X` are isomorphic over
`X`, which gives the second clause. Raynaud derives the relations (2 bis) and (2 ter) from the
exact sequence of cohomology relative to a closed subset (§3, p. 133). He finishes the proof of
his Théorème 1 by noting that both sides of the formula are additive in the sheaf and that the
formula holds trivially for a sheaf concentrated at finitely many points (§4, p. 136). Laumon
defines the local terms of a complex by additivity from those of sheaves ((2.2.1), p. 155).

## How the inputs give the formula

This derivation shows why the five inputs suffice.

**Lisse sheaves.** Let `X` be proper, `F` lisse on `U` and `F₀` the model of `F` over `Λ`.
`TorsionEulerPoincareStatement` for `F₀` gives
`χ_c(U_k̄, F₀) = rank(F₀) · χ_c(U_k̄, Λ) − Σ_{z ∉ U} deg(z) · sw_z(F₀)`. Each term is replaced by
its ℓ-adic counterpart using `LisseTorsionModelStatement`. The Swan conductors `sw_z` of both
sheaves are computed with the same chosen `PointCompletionChoice`, or are `0` when there is
none. The result is the first clause of `AdicEulerPoincareStatement`.

**Constructible complexes.** Let `X` be proper and `K` constructible on `X`. Choose a nonempty
open `U` on which all `𝓗^i K` are lisse, and let `S` be the finite set of closed points outside
`U`. Write `F_i` for the restriction of `𝓗^i K` to `U`. Its rank is
`ρ_i = dim 𝓗^i(K)_η̄` (localization, second clause). Then:

- `χ_c(X_k̄, j_! F_i) = χ_c(U_k̄, F_i)` (`ZeroExtensionLocalTermsStatement`);
- `χ_c(U_k̄, F_i) = ρ_i · χ_c(U_k̄, ℚ̄_ℓ) − Σ_{z ∈ S} deg(z) · sw_z(F_i)` (lisse case);
- `χ_c(U_k̄, ℚ̄_ℓ) = χ_c(X_k̄, ℚ̄_ℓ) − Σ_{z ∈ S} deg(z)` (localization, first clause);
- `sw_z(F_i) = sw_z(𝓗^i K)` (`LocalTermsStatement`).

`LocalTermsStatement` also gives the following facts:

- only finitely many `ρ_i` and `sw_z(𝓗^i K)` are nonzero;
- `r(K) = Σ_i (−1)^i ρ_i` and `s_z(K) = Σ_i (−1)^i sw_z(𝓗^i K)`;
- `a_z(K) = 0` for closed points `z ∈ U`.

Put these into the third clause of the localization and regroup the finite sums. With
`a_z(K) = r(K) + s_z(K) − r_z(K)` this gives
`χ_c(X_k̄, K) = r(K) · χ_c(X_k̄, ℚ̄_ℓ) − Σ_z deg(z) · a_z(K)`, the second clause of
`AdicEulerPoincareStatement`.

## Declarations used

From `Langlands.Correspondence.Laumon.EulerPoincare`, all in the namespace
`Langlands.Henniart.Laumon`:

- the inputs and the target: `TorsionEulerPoincareStatement`, `LocalTermsStatement`,
  `ZeroExtensionLocalTermsStatement` and `AdicEulerPoincareStatement`;
- the lisse invariants: `lisseComplex`, `lisseRank`, `completionSwan` and
  `PointCompletionChoice`;
- the invariants of complexes: `compactEulerCharacteristic`, `genericStalk`,
  `curveCohomologySheaf`, `zeroExtendedLisse` and `stalkRank`;
- the finite coefficient objects: `torsionGenericRank`, `torsionCompactEulerCharacteristic`,
  `torsionCompletionSwan` and `constantTorsionSheaf`;
- the open as a `k`-scheme: `openOver`.

From weil-conjectures:

- `AlgebraicGeometry.ProEtale.LisseSheaf`, `AlgebraicGeometry.ProEtale.AdicSheaf` and
  `AlgebraicGeometry.ProEtale.IsAdicLisseSheaf`;
- the pullback `(U.ι)^*ᵃ[ℓ]`, the category `Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧` and its
  monoidal unit `𝟙_`;
- `PadicAlgCl`, `AlgebraicGeometry.Scheme.IsFiniteLocallyConstantSheaf`,
  `AlgebraicGeometry.Scheme.finitePoints` and `AlgebraicGeometry.Scheme.Hom.degreeOver`.

The module imports `Langlands.MathlibBase` and `Langlands.Correspondence.Laumon.EulerPoincare`.
It sets the same local instance options as `EulerPoincare`.

## Sources

- Gérard Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
  conjecture de Weil*, Publ. Math. IHÉS 65 (1987), 131–210, `laumon-1987-fourier-weil`, file
  `/home/taskhub/central-library/Laumon--Transformation de Fourier, constantes d'equations fonctionnelles et conjecture de Weil--1987.pdf`,
  SHA-256 `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`; printed page =
  PDF page + 129. Used: (2.2.1), the local terms of a sheaf and their extension to complexes by
  additivity, p. 155; Théorème (2.2.1.2) and its references to Raynaud and SGA 5, Exp. X, §7,
  p. 156.
- Michel Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), `raynaud-1965-bourbaki-286-euler-poincare`, file
  `/home/taskhub/pilot/literature/Raynaud - Caracteristique d'Euler-Poincare d'un faisceau et cohomologie des varietes abeliennes (Seminaire Bourbaki 286).pdf`,
  SHA-256 `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`; printed page = PDF
  page + 127. Used: §3, Théorème 1 and the relations (2 bis) and (2 ter) from the exact sequence
  of cohomology relative to a closed subset, p. 133; §4, remark (a) on the reductions modulo `ℓ`
  of lattices with the same character, p. 135; formula (3) from the ℓ-adic formula (4) by
  reduction modulo `ℓ`, and the additivity of both sides of formula (2) together with the case of
  sheaves concentrated at finitely many points, p. 136.

SGA 5 was not consulted. The derivations above use only standard properties of ℓ-adic
cohomology on curves.

## Scope

The module states the two inputs and the reduction statement and proves none of them.
Compilation checks that the module elaborates and that the three statements are propositions.
It does not establish the mathematics asserted.
