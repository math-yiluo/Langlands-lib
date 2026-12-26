# Torus points from multiplicative root relations

Module `Langlands.Endoscopy.Weighted.FacetSplitCharacter`.

The module reduces the realization of a tame operator by a split chart
(`Langlands.Endoscopy.Weighted.Facet.SplitChart.Realizes`) to multiplicative relations
between the coefficients by which the automorphism must act on the root vectors. The
mathematical point is elementary: a function `f` on the roots with values in `k̄ˣ` that is
multiplicative on root sums and inverse on opposite roots extends, because `k̄ˣ` is
divisible, to a homomorphism `X*(T) → k̄ˣ` on the character lattice of the split torus `T`;
such a homomorphism is evaluation of characters at a point `s ∈ T(k̄)`, so the roots take the
values `α_a(s) = f(a)`, and `Ad s` corrects an automorphism that already moves the root lines
correctly.

## Characters from root functions

- `exists_addMonoidHom_root_eq P b f hneg hadd`: for a crystallographic root pairing `P` over
  `ℤ` with a base `b` and a divisible abelian group `A`, a function `f` on the roots with
  `f(-α_i) = -f(α_i)` and `f(α_k) = f(α_i) + f(α_j)` whenever `α_k = α_i + α_j` is the
  restriction of an additive map `M →+ A`. The proof defines the map on the root span by its
  values on the base (`RootPairing.Base.toWeightBasisInt`), checks it on all roots by the
  induction principle `RootPairing.Base.induction_add` (every root is reached from simple
  roots by adding simple roots and by negation), and extends it to `M` by Baer's criterion
  for the divisible group `A` (`Module.Baer.of_divisible`).
- `exists_units_zpow_eq`, `unitsDivisibleBy`: in an algebraically closed field every unit has
  an `n`-th root for `n ≠ 0`, so the multiplicative group is divisible.

## Injectivity

- `targetMapLinear_iso_injective`: the Lie map of an isomorphism of group schemes is
  injective.
- `adjoint_injective`: the adjoint action of a point is injective.

## Split charts

For `S : SplitChart R k`:

- `corootPoint a`: the toral point `χ ↦ ⟨χ, a^∨⟩` with values in `k̄`, and
  `corootPoint_comp` its behaviour under a lattice automorphism permuting the roots
  compatibly with the coroots.
- `SplitChart.corootVector a`: the toral vector of `corootPoint a` in the Lie algebra of the
  base change of `S.G` to `k̄`.
- `SplitChart.lift_adjoint_expand_toral`, `SplitChart.lift_adjoint_corootVector`: for a frame
  `(ϑ, n, σ)` of a weight `w` (as produced by `LeviCoordinates.exists_frame`, module
  `Langlands.Endoscopy.Weighted.FacetSplitAutomorphism`), `lift ϑ ∘ Ad n` moves the toral
  coordinates by `w` and carries the coroot vector of `a` to that of `e a`.
- `SplitChart.exists_lift_adjoint_raw`: `lift ϑ ∘ Ad n` carries each root vector `S.raw a` to
  a nonzero multiple `c₀(a) • S.raw (e a)`: it maps the root line of `a` into the root line of
  `e a`, and injectively.
- `SplitChart.realizes_of_relations`: let `t.weight τ` have finite order and be compatible
  with the coroots, and let `c : R → k̄ˣ` be the target coefficients
  `c(a) = t.residue τ a · τ.multiplier (-v(α_a))`. Assume that brackets of root vectors are
  nonzero on root triples and on opposite pairs, that opposite brackets are multiples of the
  coroot vectors, and the relations

  - `κ c(d) = c(a) c(b) κ'` whenever `α_d = α_a + α_b`, `⁅X_a, X_b⁆ = κ X_d` and
    `⁅X_{ι a}, X_{ι b}⁆ = κ' X_{ι d}`,
  - `κ = c(a) c(b) κ'` whenever `α_b = -α_a`, `⁅X_a, X_b⁆ = κ H_a` and
    `⁅X_{ι a}, X_{ι b}⁆ = κ' H_{ι a}`,

  where `ι = t.index τ`, `X_a = S.raw a` and `H_a = S.corootVector a`. Then `S` realizes `τ`.
  Proof: take the frame of `t.weight τ` and the coefficients `c₀` above. Since
  `φ = lift ϑ ∘ Ad n` is a Lie algebra automorphism, applying it to a bracket relation gives
  `κ c₀(d) = c₀(a) c₀(b) κ'` and `κ = c₀(a) c₀(b) κ'`; with the hypotheses and the
  nonvanishing of `κ` (and of `κ'`), `f = c / c₀` is multiplicative on root triples and
  satisfies `f(a) f(b) = 1` on opposite pairs. `exists_addMonoidHom_root_eq` extends the root
  function to a homomorphism `X*(T) → k̄ˣ`, and `exists_torus_characterValue_eq` (module
  `Langlands.Endoscopy.Weighted.FacetProjectionProof`) realizes this homomorphism as
  evaluation at a torus point `s`, so `α_a(s) = f(a)`. Then `lift ϑ ∘ Ad (n s)` multiplies `S.raw a`
  by `f(a) c₀(a) = c(a)`, and `SplitChart.realizes_torus_of_frame` and
  `SplitChart.realizes_lie_of_frame` give the two clauses of the realization at `g = n s`.
