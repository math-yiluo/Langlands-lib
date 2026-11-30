# The transported Swan exponent on a representative

This module compares, on one representative, the Swan predicate
`Langlands.Henniart.LocalNumerical.LadicHasSwan` of an irreducible ℓ-adic Galois class with
Laumon's slope-weighted Swan sum `ladicSwan` of `Langlands.Correspondence.Laumon.Slopes`
(Laumon 1987, (2.1.2.5), p. 152). Throughout, `K` is a nonarchimedean local field of either
characteristic with separable closure `Ω`, `Γ = Ω ≃ₐ[K] Ω`, `E = PadicAlgCl ℓ`, and
`ladicGaloisLastBreak K Ω ℓ A` is the real infimum of the nonnegative upper indices `r` at
which the absolute upper ramification group at `r` acts trivially on `A`
(`Langlands.Correspondence.HenniartLadicGaloisLastBreak`).

## Statements

- `isLadicContinuous_of_equiv`: for a topological group `G`, an isomorphism of
  finite-dimensional `E`-representations of `G` carries ℓ-adic continuity (`IsLadicContinuous`,
  continuity for the module topology on the endomorphisms) from the source to the target.
- `ladicRepresentative_properties`: every representative `A` of an irreducible ℓ-adic class
  `ρ` of rank `k + 1` (that is, `classOf A = ladicClassForget K Ω ℓ ρ`) is ℓ-adically
  continuous, irreducible and of rank `k + 1`.
- `ladicHasSwan_iff_ladicSwan_eq`: if `ℓ` is different from the residue characteristic
  (`((ℓ : ℕ) : 𝓀[K]) ≠ 0`), then for every ring homomorphism `ι : E →+* ℂ`, every
  `ρ : IrreducibleLadicClass K Ω ℓ (k + 1)`, every representative `A` of `ρ` and every
  `s : ℕ`, `LadicHasSwan K Ω ℓ ι ρ s ↔ ladicSwan (MonoidHom.id Γ) A = s`.
- `ladicGaloisLastBreak_twist`: for a character `χ : Γ →* Eˣ` trivial on absolute inertia,
  `ladicGaloisLastBreak` of the twist `FiniteRepresentation.twist χ A` equals that of `A`.

## Proofs

For `isLadicContinuous_of_equiv`, conjugation by the underlying linear equivalence is a linear
map between the endomorphism spaces, hence continuous for their module topologies, and it sends
the action of `A` to the action of `B`. `ladicRepresentative_properties` picks a certified
representative of `ρ`; it is isomorphic to `A`, so continuity transfers by the previous
statement, irreducibility transfers through the induced bijection of the associated simple
modules, and the rank is the class rank.

`ladicHasSwan_iff_ladicSwan_eq` computes both sides as the rank `k + 1` times the last break
`b = ladicGaloisLastBreak K Ω ℓ A`:

- The class transport `Langlands.Henniart.ladicWeilTransport` gives a continuous irreducible
  complex Weil class `σ` whose underlying class is the transport of `ρ`, that is, the class of
  the restriction of `A` to the Weil group with scalars extended along `ι`. A representative of
  `σ` is isomorphic to this transported action, which is therefore continuous and irreducible.
- With these two properties and the ℓ-adic continuity and irreducibility of `A`,
  `ladicSwan_eq_rank_mul_galoisLastBreak` of `Langlands.Correspondence.Laumon.IrreducibleSwanFromLastBreak`
  gives `ladicSwan (MonoidHom.id Γ) A = (k + 1) b` in `ℝ`: the slope summands of an
  irreducible action are the whole space at `b` and zero elsewhere.
- `ladicHasSwan_iff_ladicGaloisLastBreak` of `Langlands.Correspondence.HenniartLadicGaloisLastBreak`
  gives `LadicHasSwan K Ω ℓ ι ρ s ↔ (s : ℝ) = (k + 1) b`. It rests on
  `hasWeilSwan_iff_eq_weilSwanConductor` of `Langlands.Correspondence.HenniartLocalWeilSwanBreak`,
  which identifies the natural number `s` of `HasWeilSwan` (the Artin exponent of a finite
  inertia presentation minus the rank, in `ℕ`) with the rank times the last break of the Weil
  class, and on the equality of the Galois and Weil threshold sets under restriction and scalar
  extension.

The unramified case is part of these identities. If `b = 0`, the slope sum is `0`, and on the
Weil side the Artin exponent is the codimension of the inertia invariants, which is at most the
rank, so the natural subtraction gives Swan exponent `0`; both sides then say `s = 0`.

For `ladicGaloisLastBreak_twist`, the absolute upper ramification group at a nonnegative index
lies in absolute inertia (`localAbsoluteUpperRamificationGroup_antitone` and
`absoluteUpperInertia`). There `χ` is `1`, so the twisted action `g ↦ χ(g) • A(g)` is trivial
at `g` exactly when `A(g)` is; the two threshold sets, and hence their infima, coincide.

## Sources

Laumon (1987), (2.1.2.3)–(2.1.2.5), p. 152, defines the slopes of an ℓ-adic representation
and its Swan conductor `s(V) = Σ λ r(V_λ)`. Henniart (1988), §4.1, p. 510, defines the slope
`λ(σ) = inf {λ ≥ 0 : σ(G^λ) = 1}` of an ℓ-adic representation `σ` and notes
`s(σ) = n(σ) λ(σ)` when the restriction of `σ` to inertia is irreducible; §4.2, p. 510,
compares finite-image ℓ-adic and complex representations through an isomorphism of algebraic
closures of `ℚ`, preserving dimension and conductors. Here the single-slope formula is used for
every irreducible ℓ-adic representation of the Galois group: the upper ramification groups are
normal, so irreducibility concentrates the slope decomposition in one slope. For an irreducible
complex Weil representation `σ` of rank `n`, Henniart (1988), §1.2, p. 498, gives the Swan
exponent `sup(0, a(σ) − n)`, expressed by the natural subtraction in `HasWeilSwan`; the formula
is not claimed for reducible representations. The proofs above go through the last upper break
of each representative rather than through finite inertia presentations directly.
