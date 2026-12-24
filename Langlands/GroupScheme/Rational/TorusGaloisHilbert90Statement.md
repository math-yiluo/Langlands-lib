# Hilbert's Theorem 90 for a torus over small open subgroups

`Langlands.GroupScheme.TorusGaloisHilbert90Statement : Prop` states that a
torus `T` over a field `F` satisfies Hilbert's Theorem 90 over every open
subgroup of `Gal(K/F)` that fixes a large enough finite extension, for `K` a
separable closure of `F`. It is the form of Hilbert's Theorem 90 used in
J.-P. Serre, *Galois cohomology*, Springer 1997, III §4.3, step (ii) of the
proof of Theorem 4 (printed p. 145): over a finite extension splitting `T`,
the torus is a product of copies of `G_m`, and `H¹` of `G_m` vanishes
(Hilbert's Theorem 90; III §1.1, Lemma 1 for `n = 1`, printed p. 122).

## Setting

* `F` is a field and `K` a separable closure of `F` (`IsSepClosure F K`);
  `Γ = Gal(K/F) = K ≃ₐ[F] K` carries the Krull topology;
* `T` is a group scheme over `Spec F` with `IsTorus T`;
* `T(K)` is `T.affinePoints (CommAlgCat.of F K)` with the Galois action
  `σ • t`.

## Statement

There is an open subgroup `Δ₀` of `Γ` such that for every open subgroup
`Δ ≤ Δ₀` and every locally constant `a : Γ → T(K)` with
`a(δε) = a(δ) · δ • a(ε)` for all `δ, ε ∈ Δ`, there is `t ∈ T(K)` with
`a(δ) = t⁻¹ · δ • t` for all `δ ∈ Δ`.

Only the values of `a` on `Δ` enter; `a` is a map on all of `Γ` so that the
statement applies directly to restrictions of cocycles of `Γ`.

## Mathematical origin

`T` splits over a finite separable extension of `F`, which embeds in `K` as
an intermediate field `E`; take `Δ₀ = Gal(K/E)`. An open subgroup `Δ ≤ Δ₀` is
`Gal(K/L)` for its fixed field `L ⊇ E`, finite over `F`, and `T_L` is split,
`T_L ≅ G_m^r`. A locally constant cocycle of `Gal(K/L)` with values in
`T(K) = (Kˣ)^r` is a coboundary by Hilbert's Theorem 90 for `K/L`, applied in
each coordinate.

The module states the proposition and does not prove it.
