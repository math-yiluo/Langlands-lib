# Jump sets at the adjusted Chevalley point and special points of a quasi-split apartment

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:

- the number `μ` of (2.8.1) and Lemma 2.8.1, printed pp. 110–111 (PDF pp.
  141–142);
- Corollary 3.2.4 (the jump sets of `SU₃`), printed p. 150 (PDF p. 181);
- Construction 6.1.18 (the adjusted Chevalley valuation) and Definition
  6.1.20, printed pp. 206–207 (PDF pp. 237–238);
- Definition 6.3.4 (the sets `Ψ′` and `Ψ`), printed p. 218 (PDF p. 249);
- Fact 6.4.5, printed pp. 224–225 (PDF pp. 255–256), and its form for an
  arbitrary discrete valuation, Fact 6.5.1, printed p. 230 (PDF p. 261);
- Proposition 6.4.11, printed p. 228 (PDF p. 259), with Definition 1.3.39
  (special points), printed p. 29 (PDF p. 60).

The 1 November 2024 corrections, `kaletha-prasad-2024-corrections`,
SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave these items unchanged.

## Setting

`QuasiSplitAdjustedChevalleyJumpsStatement` quantifies over fields `k` and
`K` with `K/k` finite Galois, a group `G` over `k` with affine structure
morphism, and a surjective integer valuation `v` of `k` (`hv`) with
Henselian valuation ring (`hH`). It takes building data
`B : IntegerValuationBuildingData v G` and a Galois-compatible pinning
`P : GaloisCompatiblePinningData k K G` whose torus is a closed subgroup
(`hjc`) representing the centralizer of the maximal split torus `B.S`
(`hj`). Let `o = B.chevalleyPoint hv hH P hj hjc` be the unadjusted
Chevalley point of `QuasiSplitChevalleyApartment`, the point of KP
Construction 6.1.17.

The statement introduces the following local notation.

- `Φ` is the set of roots of the torus of `P` over `K`: the absolute roots.
- `IsLift β a` says that the absolute root `β` restricts to the character
  `a` of `B.S`:
  `s_K ≫ β = characterLattice.baseChange (algebraBaseMap k K) B.S a` for the
  factor `s = torusCentralizerFactor B.i hj`.
- `simple t` is the simple root of the pinning indexed by `t`, transported to
  a character of the torus over `K` along `P.torusIso`. These are the simple
  roots of the Borel subgroup of the pinning; their restrictions are the
  simple relative roots.
- `step β = henselianValueStep hv hH (rootOrbitField k K P.inclusion β)` is
  the positive generator `v_β` of the value group of the root field `k_β`,
  for the prolongation `ω` of the valuation of `k` (normalized by
  `ω(k^×) = ℤ`). KP Fact 6.5.1 writes `v_a` for this number; it is the same
  for all lifts `β` of `a`, because these are Galois conjugate.
- `μ β γ` is the supremum of `ω(x)` over the `x ∈ k_β` with `x + x̄ = 1`,
  where `x̄` is the image of `x` under every Galois element that fixes `k_γ`
  but not `k_β`. It is used only when `γ - β` is a root, and then it is the
  number `μ` of KP (2.8.1) for the separable quadratic extension
  `k_β / k_γ` (see below), since the Galois elements in question restrict to
  the nontrivial automorphism of `k_β / k_γ`. As in KP's remark after Construction 6.1.18, `μ` is computed
  for the prolongation `ω` of the valuation of `k`, not for a normalized
  valuation of `k_β`.
- `IsAdjustment w` is the condition of Construction 6.1.18 on `w ∈ V(S)`:
  for each simple relative root `a`, `a(w) = 0` if `2a` is not a relative
  root (type R1), and `a(w) = μ(β, γ) / 2` if `2a` is a relative root (type
  R2), where `β` lifts `a`, `γ` lifts `2a` and `γ - β` is a root. Then
  `β' = γ - β` is the unique other lift of `a` not orthogonal to `β`, and
  `γ = β + β'` is their sum. This is the compatible pair of KP §2.6(c) and
  Construction 6.1.18: `k_γ ⊆ k_β` and `k_β / k_γ` is separable quadratic.
  The quantification over all such `β` and `γ` expresses that `μ` does not
  depend on them.
- `J a β` is the positive generator of the jump set `J_a` of Fact 6.5.1:
  `v_β / 2` if `2a` is a relative root and `v_β` otherwise.

## Assertions

The statement asserts that an adjustment vector `w` exists and that, for
every such `w`, with `o' = o - w` (the point `(rootAnnihilator B.i).mkQ (-w) +ᵥ o`,
KP Definition 6.1.20: the adjusted Chevalley valuation is `φ - w`):

1. **Jump sets (Fact 6.5.1).** Let `a` be a nondivisible relative root with
   a lift `β`. An affine functional `ψ` on `B.Apartment` with derivative
   `rootForm B.i a`
   - lies in `B.apartment.extendedAffineRoots` (the set `Ψ′` of Definition
     6.3.4) exactly when `ψ(o') ∈ J_a`, that is, `ψ(o')` is an integer
     multiple of `J a β`;
   - lies in `B.affineRoots` (the set `Ψ`) exactly when `ψ(o') ∈ v_β ℤ`
     (`J_{a/2a} = v_a ℤ`).

   If moreover `2a` is a relative root with a lift `γ`, an affine functional
   with derivative `rootForm B.i (2a)` lies in `B.affineRoots` exactly when
   `ψ(o') ∈ v_β ℤ` if `v_γ = v_β`, and when `ψ(o') ∈ v_β (2ℤ + 1)`
   otherwise. These are cases (2) and (3) of Fact 6.5.1 (`J_{2a}`), which
   branch on the ramification index `e = e(k_β / k_{γ₀})` for the compatible
   lift `γ₀ = β + β'` of `2a`, with `β'` the other lift of `a` not orthogonal
   to `β`. Since `k_β / k_{γ₀}` is separable quadratic, `e` is `1` or `2`,
   and `v_{γ₀} = e · v_β`. Every lift `γ` of `2a` is Galois conjugate to
   `γ₀`, so `k_γ` is conjugate to `k_{γ₀}` and `v_γ = v_{γ₀}`; hence the
   test `v_γ = v_β` on an arbitrary lift `γ` reads off the index: `v_γ = v_β`
   exactly when `e = 1`, and `v_γ = 2 v_β` exactly when `e = 2`. An
   arbitrary lift `γ` need not satisfy `k_γ ⊆ k_β`; only the value steps
   are compared. Index one does not mean that `k_β / k_{γ₀}` is unramified:
   the residue field extension may be purely inseparable of degree two, as
   allowed by Fact 6.5.1, which covers arbitrary discrete valuations.
2. **Special points (Proposition 6.4.11).** For `x₀ = o` and for `x₀ = o'`,
   and every `w' ∈ V(S)`, the point `x₀ + w'` is special
   (`AffineRootSystem.IsSpecialPoint B.affineRoots`, Definition 1.3.39)
   - exactly when `a(w') ∈ J_a` for every nondivisible relative root `a`,
   - and exactly when `a(w') ∈ J_a` for every simple relative root `a`
     (the restriction of a simple root of the pinning).

   In particular (`w' = 0`) both `o` and `o'` are special.

## Relation to the source

For the jump sets KP define `J_a`, `J_{a/2a}` and `J_{2a}` as the value
sets of the adjusted Chevalley valuation on `U_a(k) - {1}`,
`U_a(k)/U_{2a}(k) - {1}` and `U_{2a}(k) - {1}` (as in (3.2.5) and (3.2.6)).
With the root-group filtrations of Definition 6.3.4 these are the levels at
`o'` of the functionals in `Ψ′` with derivative `a`, of those in `Ψ` with
derivative `a`, and of those in `Ψ` with derivative `2a`: `U_{ψ+} ≠ U_ψ`
exactly when the valuation of some element equals `ψ(o')`, and
`U_ψ ⊄ U_{ψ+} U_{2a}(k)` exactly when this holds in `U_a(k)/U_{2a}(k)`. The
statement records these characterizations of `Ψ′` and `Ψ` directly. For a
root `2a` the groups `U_{4a}` are trivial, so `Ψ` and `Ψ′` contain the same
functionals with derivative `2a`; the statement gives `Ψ` only.

Proposition 6.4.11 lets `Δ` be any set of simple relative roots; this
statement uses the simple roots of the Borel subgroup of the pinning `P`,
which is also the Borel subgroup used for Construction 6.1.18 here. KP
derive the case of the unadjusted point from that of the adjusted one by
checking that `a(w) ∈ J_a` for every nondivisible relative root `a`; for a
simple root `a` of type R2 this is `μ ∈ ω(k_β^×) = 2 J_a` (Lemma 2.8.1). The
statement asserts both cases.

This module states the proposition and does not prove it.
