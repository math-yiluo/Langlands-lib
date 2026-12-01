# Almost every prime is a Kottwitz good prime for a compact open level

The module `Langlands.Shimura.Unitary.KottwitzGoodPrimesStatement` (namespace
`Langlands.Shimura.KottwitzUnramified`) states, and does not prove, that a compact open
level of the unitary similitude group of Kottwitz's simple Shimura varieties has only
finitely many bad primes.

## Statement

Let `σ : CentralSimpleUnitaryData E K A n`: a central simple algebra `A` of dimension
`n²` over the CM field `K`, with `1 < n`, and an involution of the second kind over the
totally real field `E`. Assume `[Module.Finite ℚ A]`. Then
`KottwitzGoodPrimesCofiniteStatement σ` is the proposition:

> for every compact open subgroup `J` of `G(𝔸_f) = σ.rationalInvolution.FiniteAdelicPoints`
> (an element of `CompactOpenLevel`), there is a finite set `S : Finset ℕ` such that every
> prime `ℓ ∉ S` satisfies `IsKottwitzGoodPrime σ J.subgroup ℓ hℓ`.

The fields `E`, `K` and the algebra `A` lie in arbitrary universes `u`, `v`, `w`. The
statement has no hypothesis besides the data and instances listed above.

The predicate `IsKottwitzGoodPrime` of `Langlands.Shimura.Unitary.KottwitzChart` asks
for the following at the place `v` of `ℚ` whose ideal contains `ℓ`:

- `IsKottwitzUnramifiedAt σ v`. Every place `w` of `K` above `ℓ` has ramification index
  `1` over `ℚ` (`IsUnramifiedAt`). There is also a standard unramified chart
  `UnramifiedChart σ.toSecondKindInvolution v n`: `K_w`-algebra isomorphisms
  `K_w ⊗_K A ≃ M_n(K_w)` at the places `w ∣ ℓ`, in which the involution reads
  `θ(x)_w = J · c_w(x_{w̄})ᵀ · J`. Here `J` is the antidiagonal matrix of ones and
  `c_w : K_{w̄} → K_w` are ring homomorphisms that carry integers to integers.
- The level splits. Consider the splitting `finiteAdelicPointsSplit` of `G(𝔸_f)` into
  the points over `Π_{v ∣ ℓ} ℚ_v` and the prime-to-`ℓ` points `G(𝔸_f^ℓ)`. Under it, the
  image of `J` is a product `K_ℓ × K^ℓ`, with `K_ℓ` pulled back along `dividingLocalMap`.
  Here `K_ℓ` satisfies `IsHyperspecialLevel`: it is the level `c.level` of a standard
  unramified chart `c`, the subgroup of points whose chart coordinates lie in
  `Π_{w ∣ ℓ} GL_n(O_w)`.

The statement uses both properties of `J`.

- Openness alone is not enough. `J` could then be all of `G(𝔸_f)`, whose
  `ℓ`-component `G(ℚ_ℓ)` is never a chart level: the scalar `ℓ` lies in `G(ℚ_ℓ)` but
  not in any chart level.
- Compactness alone is not enough. `J` could then be trivial, while a chart level
  contains the nontrivial scalars of `ℤ_ℓˣ`.

The hypotheses on `σ` also matter. `CentralSimpleUnitaryData` makes `A` nonzero, with
`1 < n`. If `n = 0` and `A = 0` were allowed, every chart level would be the whole
group `G(ℚ_ℓ) ≅ ℚ_ℓˣ`. That group is not compact, so the statement would fail.

## Source

Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), printed pp. 655–656 (PDF pp. 3–4), source
`kottwitz-1992-lambda-adic-simple-shimura`. For the compact open subgroup `K` of
`G(𝔸_f)`, Kottwitz lets `S_bad` be a finite set of rational primes such that the
following conditions hold for every prime `p ∉ S_bad`:

- (a) the group `G` is quasi-split over `ℚ_p` and split over an unramified extension of
  `ℚ_p`;
- (b) `K = K^p K_p`, where `K^p` is a compact open subgroup of `G(𝔸_f^p)` and `K_p` is a
  hyperspecial maximal compact subgroup of `G(ℚ_p)`.

He also imposes a third condition, (c), on a Hecke function, which does not concern
this statement. Kottwitz takes such a finite set as given, and this statement asserts
that it exists for every compact open `K`. The Library's `IsKottwitzGoodPrime`
expresses (a) and (b) through standard unramified charts. The page `KottwitzChart.md`
explains why the chart conditions agree with Kottwitz's.

Supporting sources for the expected argument:

- Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33, part 1
  (1979), §3.9.1, printed p. 55, with its proof on p. 56 (PDF pp. 59–60), source
  `tits-1979-reductive-groups-local-fields`. Let `H` be a reductive group over a global
  field embedded in `GL_n`. Then `H(o_v) = H(L_v) ∩ GL_n(o_v)` is a hyperspecial
  subgroup of `H(L_v)` at almost all places `v`.
- Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc.
  5 (1992), §5 (printed p. 389) and §7 (printed pp. 395–396, PDF pp. 23–24), source
  `kottwitz-1992-points-shimura-finite-fields`. The setting of §7 (printed p. 395) is
  `p`-adic and unramified.
  - `F` is a finite product of unramified extensions of `ℚ_p`.
  - `B` is a matrix algebra over `F`, with an involution `*` that preserves a maximal
    order `𝒪_B`.
  - `V` is a nondegenerate skew-Hermitian `B`-module containing a self-dual
    `𝒪_B`-lattice `Λ`. An `𝒪_B`-lattice is a lattice that is an `𝒪_B`-submodule.

  Lemma 7.2 (p. 395) says the following. Let `V'` be a nondegenerate skew-Hermitian
  `B`-module that is isomorphic to `V` as a `B`-module, and let `Λ'` be a self-dual
  `𝒪_B`-lattice in `V'`. Then some isomorphism `V → V'` of skew-Hermitian
  `B`-modules carries `Λ` to `Λ'`. The lemma has an extra hypothesis in Kottwitz's
  orthogonal Case D, which does not concern unitary data. Corollary 7.3 (p. 396)
  deduces that `G(ℚ_p)` acts transitively on the `𝒪_B`-lattices in `V` that are
  self-dual up to a scalar in `ℚ_pˣ`. Kottwitz states both for the completion of
  his global data. The statements and the proof of Lemma 7.2 use only the local
  properties listed above.

## Expected argument

This sketch is not formalized here.

1. **Integral structure.** Fix an order `𝒪` of `A` that is stable under the involution.
   For almost every prime `ℓ`, all of the following hold:
   - `K` is unramified at `ℓ`;
   - `ℤ_ℓ ⊗ 𝒪` is a maximal order of `ℚ_ℓ ⊗ A`;
   - `A` splits at every place `w ∣ ℓ`.

   At such `ℓ`, `ℤ_ℓ ⊗ 𝒪` is a product of maximal orders of the factors
   `M_n(K_w)`. Each factor is `End_{O_w}(Λ_w)` for an `O_w`-lattice `Λ_w ⊂ K_wⁿ`.
   Bases of the `Λ_w` give `ℤ_ℓ ⊗ 𝒪 ≃ Π_{w ∣ ℓ} M_n(O_w)`. It remains to put the
   involution in the standard antidiagonal form.
   - At a pair of places `w ≠ w̄`, the involution exchanges the two factors. Choose
     the chart at `w̄` through the involution.
   - At a place `w = w̄`, the involution of `M_n(K_w)` is the adjoint involution of a
     Hermitian form `h` over the unramified extension `K_w / E_v`. The involution
     preserves `End_{O_w}(Λ_w)`, so the dual lattice of `Λ_w` is a multiple
     `λ Λ_w`. Since `K_w / E_v` is unramified, `λ` can be taken in `E_vˣ`.
     Rescaling `h` by an element of `E_vˣ` keeps the adjoint involution and makes
     `Λ_w` self-dual. The antidiagonal form of `J` has the self-dual lattice
     `O_wⁿ`.
   - Apply Lemma 7.2 of Kottwitz with `B = F = K_w` and `𝒪_B = O_w`. A Hermitian
     form `h` gives the skew-Hermitian form `tr_{K_w/ℚ_ℓ}(δ h)`, for a unit `δ` of
     `O_w` with `c(δ) = -δ`. Since `K_w / ℚ_ℓ` is unramified, the two forms have the
     same self-dual `O_w`-lattices. The lemma gives an isometry carrying `Λ_w` to
     `O_wⁿ`.

   Then `K_ℓ := G(ℚ_ℓ) ∩ (ℤ_ℓ ⊗ 𝒪)ˣ` is the level of a standard unramified chart.
2. **Lower bound on `J`.** `J` is open, so it contains an open subgroup
   `U = Π_{ℓ ∉ S₁} K_ℓ × U_{S₁}` for a finite set `S₁`.
3. **Upper bound on `J`.** `J` is compact, so finitely many translates `gU` cover it.
   Every point `g` of `G(𝔸_f)` has `ℓ`-component in `K_ℓ` for almost every `ℓ`, since
   `g`, `g⁻¹` and the multiplier are integral almost everywhere. So the `ℓ`-component
   of `J` lies in `K_ℓ` for `ℓ` outside a finite set `S₂`.
4. **Splitting.** For `ℓ ∉ S₁ ∪ S₂` (and outside the finite set of step 1), the
   projection of `J` to `G(ℚ_ℓ)` is `K_ℓ` and `J ⊇ K_ℓ × 1`. Hence `J = K_ℓ × J^ℓ`,
   where `J^ℓ` is the projection of `J` to `G(𝔸_f^ℓ)`.
