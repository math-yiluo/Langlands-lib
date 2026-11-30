# Surjectivity of the `ℓ`-adic Tate module map of a Chevalley quotient

`Langlands.AbelianScheme.ChevalleyQuotientTateSurjectiveStatement` states the right exactness
of `ℓ`-adic Tate modules for a Chevalley decomposition of a commutative algebraic group over
an algebraically closed field: if `q : G → B` is a homomorphism onto an abelian variety whose
kernel is a smooth connected affine group, then the map `T_ℓ(G) → T_ℓ(B)` induced by `q` is
surjective. The module states the proposition and does not prove it.

## Statement

The universe is `u`. The data are:

- an algebraically closed field `k` and a prime `ℓ` with `(ℓ : k) ≠ 0`;
- a commutative group scheme `G` over `Spec k`;
- an abelian scheme `B` over `Spec k`;
- a homomorphism `q : G ⟶ B.toCommGroupScheme` whose underlying morphism of schemes
  `CommGroupScheme.hom q` is smooth and surjective, and whose scheme-theoretic kernel
  `CommGroupScheme.kernel q` has a smooth and affine structure morphism
  (`IsAffineHom`) and a connected underlying scheme.

These are the hypotheses on `q` in `CommutativeChevalleyTateRankStatement` (in
`Langlands/AbelianScheme/CommutativeChevalleyTateRankStatement.lean`) and those produced by
`CommutativeChevalleyStatement`; no dimension, quasi-compactness or connectedness hypothesis
on `G` itself is imposed.

Write `T_ℓ(G)` for `GroupScheme.Tate.PrimeAdic.Integral G.toGrp (Over.mk (𝟙 _)) ℓ`, the
integral `ℓ`-adic Tate module of `G` formed from its points over `Spec k` itself: the
`ℤ_ℓ`-module of sequences `(x_m)` with `x_m` a `k`-point of `G` killed by `ℓ^m` and
`ℓ · x_{m+1} = x_m` (`Langlands/AbelianScheme/Tate/PrimeAdic.lean`). The conclusion is that
the `ℤ_ℓ`-linear map

`GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q) : T_ℓ(G) → T_ℓ(B)`

is surjective. Since the rational Tate module `GroupScheme.Tate.PrimeAdic.Rational` is
`ℚ_ℓ ⊗_{ℤ_ℓ} T_ℓ` and `GroupScheme.Tate.PrimeAdic.rationalMap` is the base change of `map`,
the statement implies the surjectivity of `V_ℓ(G) → V_ℓ(B)`; the Lean statement records only
the integral form.

## Mathematical content

Write `K` for the kernel of `q`, a smooth connected commutative affine group over `k`.

1. *`q` is surjective on `k`-points.* For a `k`-point `b` of `B`, the fibre of `q` over `b` is
   a nonempty `k`-scheme, smooth (in particular locally of finite type) over the
   algebraically closed field `k`, so it has a `k`-point.
2. *`K(k)` is `ℓ`-divisible.* Multiplication by `ℓ` on `K` is étale because `ℓ` is invertible
   in `k`, so its image is an open subgroup of the connected group `K`, hence all of `K`; its
   fibres over `k`-points are then nonempty `k`-schemes of finite type and have `k`-points.
   (Equivalently: `K = T × U` with `T` a torus, whose `k`-points `(k^×)^μ` form a divisible
   group, and `U` unipotent, whose `k`-points form a group killed by a power of the
   characteristic exponent `p ≠ ℓ` when `p > 1`, or a `ℚ`-vector space when `p = 1`.)
3. *Lifting compatible systems.* By 1 and 2, every `ℓ^m`-torsion point `b` of `B(k)` lifts to an
   `ℓ^m`-torsion point of `G(k)`: if `g` lifts `b`, then `ℓ^m g ∈ K(k)` equals `ℓ^m κ` for some
   `κ ∈ K(k)`, and `g - κ` is the required lift. Moreover, multiplication by `ℓ` maps the
   `ℓ^{m+1}`-torsion of `K(k)` onto its `ℓ^m`-torsion, again by 2. Given `(b_m) ∈ T_ℓ(B)` and a
   lift `g_m` of `b_m` killed by `ℓ^m`, choose a lift `h` of `b_{m+1}` killed by `ℓ^{m+1}`;
   then `ℓ h - g_m` is an `ℓ^m`-torsion point of `K(k)`, equal to `ℓ κ` for an
   `ℓ^{m+1}`-torsion point `κ` of `K(k)`, and `g_{m+1} = h - κ` satisfies
   `ℓ g_{m+1} = g_m`. Induction produces a compatible system `(g_m) ∈ T_ℓ(G)` mapping to
   `(b_m)`. No finiteness of the torsion of `K(k)` is used.

Together with the left exactness of `T_ℓ` this gives the exact sequence
`0 → T_ℓ(K) → T_ℓ(G) → T_ℓ(B) → 0`.

This is the right half of the exact sequences (2.1.6) and (2.1.8) of Grothendieck,
*Modèles de Néron et monodromie*, SGA 7 I, Exposé IX (Lecture Notes in Mathematics 288,
1972), in the registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, 2.1.5–2.1.8. There `A_o^o`
is the identity component of the special fibre of a Néron model, an extension (2.1.3) of an
abelian variety `B_o` by a smooth connected affine group `L_o` with largest torus `T_o` and
unipotent quotient `U_o = L_o / T_o` (2.1.2), (2.1.4). The source observes that `A_o^o` is
`ℓ`-divisible for `ℓ` different from the characteristic, deduces the exact sequence (2.1.6)
`0 → T_ℓ(T_o) → T_ℓ(A_o^o) → T_ℓ(A_o^o / T_o) → 0`, identifies
`T_ℓ(A_o^o / T_o) ≅ T_ℓ(B_o)` (2.1.7), and writes the result as (2.1.8)
`0 → T_ℓ(T_o) → T_ℓ(A_o^o) → T_ℓ(B_o) → 0`. The Lean proposition is the surjectivity in
(2.1.8), for an arbitrary commutative group with a given Chevalley decomposition over an
algebraically closed field in place of `A_o^o`, and with the Tate modules taken as modules
of compatible systems of `k`-points.
