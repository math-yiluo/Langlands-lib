# Uniqueness of `κ`-lifts

The module `Langlands.BaseChange.CyclicInductionKappaLiftUniqueStatement` defines the
proposition `CyclicInductionKappaLiftUniqueStatement.{u, v, uV, uV', uW}`: a `κ`-lift is unique up
to isomorphism (Henniart–Herb 1995, 3.11, Corollary). The module states the result and does not
prove it.

## The statement

The setting is that of `CyclicInductionDiscreteSeriesLiftStatement` and
`CyclicInductionDiscreteSeriesTemperedStatement`:

- `F : Type u` and `E : Type v` are nonarchimedean local fields given by instances, `F` of
  characteristic zero, `E` a finite extension of `F` with its module topology;
- `σ₀ : E ≃ₐ[F] E` generates a cyclic Galois group of order `d` (`IsCyclicAlgebra σ₀ d`), and
  `m > 0`;
- `κ : Fˣ →* Circle` is continuous with kernel the norm group `LocalClassField.normSubgroup F E`;
- `b` is an `F`-basis of `E`, and `e₀ ≠ 0` satisfies `σ₀ e₀ = (-1)^(m(d-1)) e₀`; these define the
  embedding `GL_m(E) → GL_{md}(F)` and the transfer factor used by `IsKappaLift`.

Let `τ` be an irreducible admissible representation of `GL_m(E)` on `W : Type uW`, and let `π`
on `V : Type uV` and `π'` on `V' : Type uV'` be irreducible admissible representations of
`GL_{md}(F)`. If `IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c` and
`IsKappaLift b κ σ₀ e₀ τ hτ π' hπ' A' c'` hold, for any intertwiners `A`, `A'` and constants `c`,
`c'`, then `Nonempty (π.Equiv π')`.

The two carrier universes `uV` and `uV'` are independent. The topological instances of the two
general linear groups are those of `LocalFieldTopology`, as in the other statements of the
family.

## Relation to the source

Henniart–Herb define `π` to be a `κ`-lift of `τ` (Definition 3.7, printed p. 141) when
`π ≅ κπ` and, for a nonzero intertwining operator `A_π` (unique up to a scalar), there is a
nonzero constant `c` with the following property. Let `φ` be a locally constant function on
`GL_{md}(F)` with compact support in the regular semisimple set `G′`. Let `f` be a locally
constant function on `GL_m(E)` with compact support in `H ∩ G′`, the elements whose images
under the restriction-of-scalars embedding `GL_m(E) → GL_{md}(F)` are regular semisimple. If
`φ` and `f` have matching orbital integrals (3.4–3.6), then the twisted character
`Θ^κ_π(φ) = tr(π(φ) A_π)` equals `c Θ_τ(f)`. `IsKappaLift` is this condition: `φ` satisfies
`IsRegularSupported`, `f` is nonzero only at elements `h` with `restrictionEmbedding b m h`
regular semisimple, `φ` and `f` satisfy `AreKappaMatching`, `A` is a nonzero operator with
`IsKappaIntertwiner κ π A`, and `c` is nonzero; rescaling `A` rescales `c`. Both support
conditions matter: matching orbital integrals alone do not restrict the support of `f`.

The two directions of the intertwiner differ. The relation displayed in §3.7 is
`A_π π(g) = κ(det g) π(g) A_π`, so `A_π` maps `π` to its twist `(κ ∘ det) ⊗ π`.
`IsKappaIntertwiner κ π A` is the inverse convention `π(g) A = κ(det g) A π(g)`: `A` maps the
twist `(κ ∘ det) ⊗ π` to `π`, and the inverse of an operator `A_π` of §3.7 is such an `A`. The
Library's direction gives `Θ^A_π(x⁻¹ γ x) = κ(det x) Θ^A_π(γ)` on the regular set. This is the
covariance of the twisted characters in §3.9 (printed p. 143), and it pairs with the inverse
covariance of the `κ`-weighted orbital integrals (§3.6, Remark 2), so it is the direction under
which the matching identity of Definition 3.7 is consistent. The page of `KappaLift` gives the
computation.

The source argument for uniqueness (3.11, printed pp. 144–146): every locally constant function
on `GL_{md}(F)` with compact support in `G′` has a matching function on `GL_m(E)` with compact
support in `H ∩ G′` (Theorem 3.8 (i), printed p. 142). Hence if `π` and `π'` are both `κ`-lifts of `τ`, with constants `c` and `c'`, then
`c' Θ^κ_π − c Θ^κ_{π'}` vanishes on the regular set. The twisted characters of pairwise
inequivalent irreducible representations `ρ` with `ρ ≅ κρ` are linearly independent on the
regular set (Corollary 3.9 (ii), printed p. 143, from Theorem 3.9 (ii), which Henniart–Herb
derive from Harish-Chandra in characteristic zero). Since `c` and `c'` are nonzero, `π ≅ π'`.

The Corollary applies to every irreducible admissible `τ` in the setting of §§3.1–3.3 (printed
pp. 139–140), including the positive rank and the choice of `e₀` defining the transfer factor.
Section 3.1 fixes `m ≥ 1`. Lemma 3.2 chooses `e₀ ∈ Eˣ` with `e₀ Δ̃(γ) ∈ Fˣ` for every regular
`γ`, by requiring `σ₀ e₀ = (-1)^(m(d-1)) e₀`, and §3.3 defines the transfer factor by applying
`κ` to `e₀ Δ̃(γ)`. Without this condition the transfer factor is not defined: for `m = 1` and a
quadratic extension, `e₀ = 1` leaves `Δ̃(γ) = γ − σ₀ γ` nonzero and outside `F`. The Lean
statement exposes these standing conditions as the binders `0 < m`, `e₀ ≠ 0` and
`σ₀ e₀ = (-1)^(m(d-1)) e₀`. The restriction to characteristic zero agrees
with the source, which proves Theorem 3.9 in characteristic zero and only sketches positive
characteristic.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e` (PDF page = printed
  page − 130). §§3.1–3.3 (setting, Lemma 3.2 and the transfer factor), printed pp. 139–140;
  Definition 3.7, printed p. 141; Theorem 3.8, printed p. 142; Theorem 3.9 and Corollary,
  printed pp. 142–143; Proposition 3.11 and Corollary, printed pp. 144–146.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
