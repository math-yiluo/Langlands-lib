# A cusp form with nonvanishing `κ`-orbital integrals for an unramified character `κ`

The module `Langlands.BaseChange.KappaUnramifiedCuspidalTestStatement` states, as the
proposition `KappaUnramifiedCuspidalTestStatement.{u}`, that for an unramified character `κ` of
`F^×` with `κ^n = 1` there is a compactly supported cusp form on `GL_n(F)` whose `κ`-orbital
integrals are nonzero on a nonempty open set of regular elliptic elements. The module states
this and does not prove it.

## Notation (Library)

- `HasVanishingConstantTerms f` (module `Langlands.BaseChange.CuspForm`): for every standard
  block shape with at least two blocks and every Haar measure on the unipotent radical `N` of
  the corresponding parabolic subgroup, the functions `u ↦ f(x u y)` are integrable on `N` and
  their integrals vanish, for all `x, y ∈ GL_n(F)`.
- `IsRegularElliptic γ` (module `Langlands.JacquetLanglands.RegularElliptic`): the
  characteristic polynomial of `γ` is separable and irreducible over `F`.
- `glCentralizer γ` (module `Langlands.BaseChange.OrbitalIntegral`): the centralizer of `γ` in
  `GL_n(F)`. `IsCompatible (glCentralizer γ) μ μγ νγ` (namespace
  `Langlands.QuotientIntegration`): `νγ` is a nonzero, regular, right-invariant measure on the
  quotient `glCentralizer γ \ GL_n(F)` satisfying the Weil formula with `μ` and `μγ`.
- `kappaOrbitalIntegral κ γ νγ f` (module `Langlands.BaseChange.CyclicInductionTransfer`):
  Henniart–Herb's `κ`-orbital integral `∫_{G_γ\G} f(g⁻¹ γ g) κ(det g) dνγ(g)` when `κ ∘ det` is
  trivial on the centralizer `G_γ`, and `0` otherwise.
- `LocalField.residueNormalizedAbsoluteValue F` (module
  `Langlands.LocalField.ResidueNormalization`): the normalized absolute value of `F`, with
  `|ϖ| = q⁻¹` for a uniformizer `ϖ` and residue field of cardinality `q`. Its value is `1`
  exactly on the units of the ring of integers.

## Statement

Let `F : Type u` be a nonarchimedean local field of characteristic zero, `n` a positive integer
and `κ : Fˣ →* Circle` a continuous character that is unramified (`κ x = 1` whenever
`residueNormalizedAbsoluteValue F x = 1`) and satisfies `κ ^ n = 1`. The statement introduces
the instances `T2Space`, `LocallyCompactSpace` and `TotallyDisconnectedSpace` on `GL_n(F)` and
the Borel σ-algebra on `GL_n(F)`. Then there are

- a Schwartz–Bruhat function `f` on `GL_n(F)` with `HasVanishingConstantTerms f`, and
- an open nonempty set `U ⊆ GL_n(F)`

such that every `γ ∈ U`

- is regular elliptic,
- has `κ (det c) = 1` for every `c` in its centralizer, and
- has `kappaOrbitalIntegral κ γ νγ f ≠ 0` for every Haar measure `μ` on `GL_n(F)`, every
  right-invariant Haar measure `μγ` on its centralizer and every quotient measure `νγ`
  compatible with `μ` and `μγ`.

## Sources and correspondence

- Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples `p`-adiques*, in
  Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur un corps local*
  (1984), `bdkv-1984-representations-local-field`, SHA-256
  `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3`, A.2.c, printed
  pp. 46–48. In their global argument for the density theorem they choose a finite place `v₁`
  where the group has a smooth model with reduction map `G(O_{v₁}) → G(F_q)`, a cuspidal
  representation `ρ` of `G(F_q)` with nonzero character at the reduction of a regular element
  `γ_{v₁}`, the compactly induced representation `Ind_{Z G(O_{v₁})}^{G} ρ` (a finite sum of
  supercuspidal representations), and a coefficient `f_{v₁}` of a component with nonzero
  orbital integral at `γ_{v₁}`. This is the untwisted precedent for choosing the auxiliary
  cuspidal test. Its coefficient is compactly supported modulo the centre, and the choice at
  `v₁` asks only for a regular element; regular elliptic support is imposed at a distinct
  place `v₂`. The statement here asks for more: a compactly supported test whose `κ`-orbital
  integrals are nonzero on an open set of regular elliptic elements at the cuspidal place
  itself.
- Henniart, *On the local Langlands conjecture for `GL(n)`: the cyclic case*, Ann. of Math.
  123 (1986), `henniart-1986-cyclic`, SHA-256
  `096fba993b7368b1af9f7cc1f0c053e5436ba447f291c2acd402f058eb44b0ba`, 5.20, printed
  pp. 176–177. There `E/F` is unramified of degree `n` and the central character is
  unramified. Henniart takes a coefficient `h` of a very cuspidal representation `τ` of level
  one of `Z C = F^× GL_n(O_F)`, extends it by zero outside `Z C`, and sets `f(g) = h(g⁻¹)`, a
  coefficient of the contragredient `τ∨`. At an element `D` of `O_E` whose reduction generates the residue
  field of `E`, every `x` with `x D x⁻¹ ∈ Z C` lies in `Z C`, and the orbital integral of `f` at
  `D` equals `c f(1) χ_{τ∨}(D)` with `c ≠ 0`, where `χ_{τ∨}` is the character of `τ∨`. The Lemma chooses `h` with `f(1) = 1`, and shows that the character
  value is nonzero for a suitable `D`: by the construction of the cuspidal representations of
  `GL_n(F_q)` it is proportional to a sum `Σ_g θ(D̄^g)` over the Galois group of the residue
  extension, for a regular character `θ`, and this sum is nonzero for some `D` (in full when `q`
  is large compared with `n`, with a sketch of the remaining cases, printed p. 177). This is the
  closely related unramified elliptic calculation; Henniart's coefficient is compactly supported
  modulo the centre, whereas the test function stated here has compact support.
- Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
  fondamental*, Canad. J. Math. 43 (1991),
  `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`, Lemme III.1 and its
  proof, printed pp. 858–859, proposes to adapt the argument of Deligne–Kazhdan–Vignéras to the
  `κ`-orbital integrals of `GL_n`. In that adaptation the global character `κ'` globalizing `κ`
  has at the cuspidal place a component that is in general not trivial, and the global
  elements must be elliptic there. If the global cyclic extension has degree `d`, then at a
  place inert and unramified in it the local component of `κ'` is unramified of order `d`. The
  statement here applies when `d` divides `n`, as in Waldspurger's setting `n = mr`
  (Introduction, printed p. 852), where `r` is the degree of the extension. When `κ^n ≠ 1` the
  `κ`-orbital integrals vanish anyway, because every centralizer contains the scalar matrices,
  on which `κ ∘ det` is `z ↦ κ(z)^n`. The open set `U` serves to choose a regular elliptic
  element at the cuspidal place.

The statement is derived: no source prints it in this form. Its test function has compact
support on `GL_n(F)` instead of compact support modulo the centre.

## Why it is true (sketch)

The following outline is explanation only; the module proves nothing.

Let `O` be the ring of integers, `q` the cardinality of the residue field and `K = GL_n(O)`.
Let `ρ` be an irreducible cuspidal representation of `GL_n(F_q)`, inflated to `K`, and let `f`
be its character on `K`, extended by `0` outside `K`. Integration of `f` along the unipotent
radical `N` of a proper standard parabolic subgroup, after translation, reduces to sums of the
character of `ρ` over cosets of `N(F_q)` and `N(O)` translates; these vanish because `ρ` has no
nonzero vectors fixed by `N(F_q)`. So `f` has vanishing constant terms.

Let `γ₀ ∈ K` be an element whose reduction `γ̄₀` generates the field `F_{q^n}` over `F_q` and at
which the character of `ρ` is not zero (such a pair exists: by Green's formula the character of
the cuspidal representation attached to a regular character `θ` of `F_{q^n}^×` takes the value
`(-1)^{n-1} Σ_i θ(x^{q^i})` at such an element `x`). Let `U` be the set of elements of `K` whose
reduction is conjugate to `γ̄₀`, an open neighbourhood of `γ₀`. For `γ ∈ U`, `F[γ]` is the
unramified extension of degree `n` and its ring of integers is `O[γ]`, so `γ` is regular
elliptic. Its centralizer `F[γ]^×` has determinants `N(F[γ]^×)`, whose valuations are
multiples of `n`; as `κ` is unramified with `κ^n = 1`, `κ ∘ det` is trivial on the centralizer.
The `O[γ]`-lattices of `F^n` are the multiples `ϖ^k O[γ]`, so `g⁻¹ γ g ∈ K` holds exactly for
`g ∈ G_γ K`. On `G_γ K`, `κ(det g) = 1` and `f(g⁻¹ γ g) = f(γ)`, the character value of `ρ` at
`γ̄₀`. The `κ`-orbital integral is the measure of `G_γ \ G_γ K` times this nonzero value.
