# Exchanging two Iwasawa integrals of a Levi-covariant function

Module `Langlands.Representation.Plancherel.CovariantIwasawaExchange`, namespace
`Langlands.Plancherel.CovariantIwasawaExchange`. It is generic: it works in an arbitrary
second countable topological group with its Borel σ-algebra and mentions no group scheme.

The Library's `LeviInvariantIwasawaExchange.integral_exchange` compares
`∫_K ∫_{U'} Θ(u' k)` and `∫_K ∫_U Θ(u k)` for a function `Θ` invariant under left translation
by a common Levi `M`. This module gives a coordinate integral identity for a function
`Ψ` that is covariant under `M` and invariant under left translation by the specified
points `a(z)`. In the block-parabolic application, `a` parametrizes the intersection
of the two radicals, and `b` and `c` supply the complementary coordinates.

## Setting

`G` is a topological group, second countable, with Borel σ-algebra. `M`, `U`, `U'`, `K` are
subgroups, `K` open. The hypotheses on `K` are those of `integral_exchange`: `M` normalizes
`U` and `U'`, `G = M U K` and `G = M U' K` (`hfacU`, `hfacU'`), and
`m u ∈ K ↔ m ∈ K ∧ u ∈ K`, `m u' ∈ K ↔ m ∈ K ∧ u' ∈ K` (`hsplitU`, `hsplitU'`).

The measures are: a left-invariant s-finite `μ` on `G`; an s-finite `μM` on `M`, invariant
under left and right translations, with `μM(M ∩ K) = 1`; left-invariant s-finite `μU`, `μU'`
with `μU(U ∩ K) = μU'(U' ∩ K) = 1`, and `μU'` also right invariant. Coordinates are three
measurable maps `a : X₀ → G`, `b : X → G`, `c : X' → G` from measurable spaces with s-finite
measures `ν₀`, `ν`, `ν'`. The theorem assumes the following equalities of image measures
in `G`.

- `hab`: `μU'` and `ν₀ × ν` have the same image under `u ↦ u` and `(z, x) ↦ a(z) b(x)`;
- `hba`: `μU'` and `ν × ν₀` have the same image under `u ↦ u` and `(x, z) ↦ b(x) a(z)`;
- `hac`: `μU` and `ν₀ × ν'` have the same image under `u ↦ u` and `(z, y) ↦ a(z) c(y)`.

Scalings: `χ, cV, ρ : M → ℝ≥0`. `χ` is measurable and multiplicative, equal to `1` on `M ∩ K`,
and conjugation by `m⁻¹` multiplies `μU'` by `χ(m)`:
`∫ F(m⁻¹ u m) dμU'(u) = χ(m) ∫ F dμU'` (`hcU'`). Conjugation by `m⁻¹` multiplies the
coordinate measure of `b` by `cV(m)`: `∫ F(m⁻¹ b(y) m) dν(y) = cV(m) ∫ F(b(y)) dν(y)` (`hcV`).
Finally `ρ(m) cV(m) = χ(m)` (`hρ`).

## Results

- `lintegral_eq_of_map_eq`, `integrable_iff_of_map_eq`, `integral_eq_of_map_eq`: two measures
  with the same image in `G` integrate a function on `G` alike, and integrability transfers.
- `covariantCutoff K ν b μM χ`: the cutoff
  `φ(x) = ∫_M χ(m) ∫_X 1_K(m b(y) x) dν(y) dμM(m)`, with values in `[0, ∞]`;
  `measurable_covariantCutoff`.
- `covariantCutoff_mul`: `φ(m₀ x) = cV(m₀) χ(m₀⁻¹) φ(x)`. Write
  `m b(y) m₀ = (m m₀)(m₀⁻¹ b(y) m₀)`, apply `hcV`, and substitute `m ↦ m m₀⁻¹` with the right
  invariance of `μM`.
- `lintegral_covariantCutoff`: `∫_{X₀} φ(a(z) x) dν₀(z) = 1` for every `x`. After exchanging
  the integrals, `hba` turns the inner double integral into `∫_{U'} 1_K(m u x) du`. For
  `x = m₁ u₁ k₁` this is `∫_{U'} 1_K(m m₁ (m₁⁻¹ u m₁) u₁) du = χ(m₁) 1_K(m m₁) μU'(U' ∩ K)`, by
  `hcU'`, the right invariance of `μU'` and the splitting. The substitution `m ↦ m m₁⁻¹` and the
  multiplicativity of `χ` leave `∫_M χ(m) 1_K(m) dm = μM(M ∩ K) = 1`.
- `integral_mul_cutoff`: if `Ψ(a(z) y) = Ψ(y)`, then
  `∫_{X₀} Ψ(a(z) y) φ(a(z) y) dν₀(z) = Ψ(y)`, with `φ` read through `ENNReal.toReal`; the
  values `φ = ∞` form a null set because the integral is `1`.
- `integral_exchange_covariant` (**main theorem**): if `Ψ : G → ℂ` is measurable,
  `Ψ(a(z) x) = Ψ(x)`, `Ψ(m x) = ρ(m) Ψ(x)` for `m ∈ M`, and `(k, x) ↦ Ψ(b(x) k)` is integrable
  on `K × X` for `μ|_K × ν`, then

  ```
  ∫_K ∫_X Ψ(b(x) k) dν(x) dμ(k) = ∫_K ∫_{X'} Ψ(c(y) k) dν'(y) dμ(k).
  ```

- `integrable_coordinates`: if `Ψ` is invariant under right translation by an open subgroup,
  `K` is compact open, `μ` is finite on compact sets and `x ↦ Ψ(b(x) k)` is integrable for every
  `k ∈ K`, then `(k, x) ↦ Ψ(b(x) k)` is integrable on `K × X`. This is the Library's
  `LeviInvariantIwasawaExchange.integrable_iwasawaCoordinates` with the coordinate map `b` in place
  of the inclusion of a subgroup: `k ↦ ∫_X ‖Ψ(b(x) k)‖` is right invariant under the open subgroup,
  hence continuous and integrable on the compact `K`.

## Proof of the main theorem

Put `Θ = Ψ φ`. By `covariantCutoff_mul` and `hρ`,
`Θ(m x) = ρ(m) cV(m) χ(m⁻¹) Θ(x) = χ(m) χ(m⁻¹) Θ(x) = Θ(x)`, so `Θ` is left `M`-invariant.
For every `k`, `hab`, Tonelli, the invariance of `‖Ψ‖` under the points `a(z)` and
`lintegral_covariantCutoff` give `∫_{U'} ‖Θ(u k)‖ du ≤ ∫_X ‖Ψ(b(x) k)‖ dx`, so
`(k, u) ↦ Θ(u k)` is integrable on `K × U'`. The Library's `integral_exchange` (with
`V = U'`) gives integrability on `K × U` and
`∫_K ∫_{U'} Θ(u k) = ∫_K ∫_U Θ(u k)`. For almost every `k`, `hab` and Fubini
(`integral_prod_symm`) give `∫_{U'} Θ(u k) du = ∫_X ∫_{X₀} Θ(a(z) b(x) k) dz dx`, and
`integral_mul_cutoff` reduces the inner integral to `Ψ(b(x) k)`. In the same way, `hac` gives
`∫_U Θ(u k) du = ∫_{X'} Ψ(c(y) k) dy` for almost every `k`. The three equalities give the
theorem.

## Source and provenance

This is an internal lemma, a generalization of `LeviInvariantIwasawaExchange.integral_exchange`.
It is the integration step of the adjoint property of standard intertwining integrals between
two parabolic subgroups `P = M U` and `P' = M U'` with a common Levi and intersecting
radicals: J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, IV.1 (11), printed p. 283 (PDF
p. 49, registered `waldspurger-2003-plancherel`), states
`⟨J_{P'|P}(π) f, f'⟩ = ⟨f, J_{P|P'}(π̌) f'⟩` for all `P, P'` with Levi `M`, without proof.
F. Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), §2.4, printed p. 328 (PDF
p. 33, registered `shahidi-1981-certain-l`), obtains the adjoint
`A(ν, π, w)* = A(-w(ν̄), w(π), w⁻¹)` of the standard intertwining operators by another route,
through the adjoint of `J_{P|P'}` and the right translation by `w`. The Lean proof derives
the coordinate integral identity by a cutoff `φ` that reduces it to the `M`-invariant exchange.

## Axioms

No `sorry` and no new axioms.
