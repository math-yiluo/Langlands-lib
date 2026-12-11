# Principal series along a quotient with kernel in the torus

This module compares the unramified principal series of two locally compact groups `G` and
`A`, each with Borel data in the sense of `PrincipalSeries.BorelData` (see
[SimilitudePrincipalSeries](SimilitudePrincipalSeries.md)), along a homomorphism `p : G → A`
that behaves like the quotient of a reductive group by a central subgroup of its maximal torus.
The result is the representation-theoretic half of the adjoint comparison in Labesse (1990),
pp. 525–526: once the inducing character factors as `χ = ξ|_M · (ψ ∘ p_T)`, the principal
series `I(χ)` twisted by `ξ⁻¹` is the inflation of `I(ψ)`.

## Declarations

- `modulus_transport`, `halfModulus_transport`: let `pT : M → M_A` be a homomorphism with
  `pT m = p m` in `A`, and let `e : U ≃ₜ* U_A` be a topological isomorphism of the unipotent
  radicals with `e u = p u`. Then the Haar modulus of conjugation by `pT m` on `U_A` equals that
  of conjugation by `m` on `U`, and so do the half moduli.
- `exists_radicalEquiv`: with `G` second countable and `A` Hausdorff, a continuous
  homomorphism `p` mapping `U` onto `U_A` whose kernel lies in `M` restricts to a topological
  isomorphism `U ≃ₜ* U_A`.
- `BorelData.principalSeries_ext`, `BorelData.eval_mul_covariant`,
  `BorelData.exists_openSubgroup_eval`, `BorelData.principalSeriesFunction`,
  `BorelData.eval_principalSeriesFunction`: a principal series vector is determined by its
  values; its values satisfy `f(u m x) = δ^{1/2}(m) χ(m) f(x)`; it is right invariant under an
  open subgroup; and conversely a covariant, right-smooth function `G → ℂ` is a principal
  series vector with those values.
- `nonempty_equiv_twist_principalSeries`: the main comparison, stated below.

## The comparison

Assume `G` is second countable and `A` is Hausdorff, and let `p : G →* A` be continuous and
surjective, `pT : M →* M_A` surjective with `pT m = p m`, `p` maps `U` onto `U_A`, and every
`x` with `p x = 1` lies in `M`. Let `χ` and `ψ` be unramified characters of `M` and `M_A` and
`ξ : G →* ℂˣ` a character trivial on `U` and on the level, with
`χ = ξ|_M · (ψ ∘ pT)`. Then `twist ξ⁻¹ I(χ)` and `I(ψ) ∘ p` are equivalent representations
of `G`.

## Proof

The open mapping theorem for σ-compact groups (`MonoidHom.isOpenMap_of_sigmaCompact`) makes
`p` open, and makes its restriction `U → U_A` open; that restriction is injective because its
kernel lies in `M ∩ U = 1`. This gives the topological isomorphism of `exists_radicalEquiv`.
Conjugation by `pT m` on `U_A` is conjugation by `m` on `U` transported along `e`, so the Haar
moduli agree by `Langlands.Aubert.General.mulEquivHaarChar_trans_symm`; this is
`modulus_transport`, and the half moduli follow from `Triple.halfModulus_apply`.

The equivalence is `Φ F = (x ↦ ξ(x) F(p x))` from `I(ψ)` to `I(χ)`.

- `Φ F` is covariant: for `u ∈ U` and `m ∈ M`, the covariance of `F` at
  `p(u) p(m) p(x)` with `p(u) ∈ U_A` and `p(m) = pT(m)` gives the factor
  `δ_A^{1/2}(pT m) ψ(pT m)`, which equals `δ^{1/2}(m) χ(m) ξ(m)⁻¹` by the modulus comparison
  and the factorization of `χ`, while `ξ(u) = 1`.
- `Φ F` is right invariant under the open subgroup `p⁻¹(K_F) ∩ K`, where `K_F` fixes `F` and
  `K` is the level, on which `ξ` is trivial.
- `Φ` intertwines `ξ⁻¹ ⊗ I(χ)` and `I(ψ) ∘ p`, since `ξ(xg) = ξ(x)ξ(g)` and
  `p(xg) = p(x)p(g)`.
- `Φ` is injective because `p` is surjective and the values of `ξ` are units.
- `Φ` is surjective. For `f ∈ I(χ)` put `h(x) = ξ(x)⁻¹ f(x)`. If `p x = p y` then
  `c = x y⁻¹` lies in `M` with `pT c = 1`, so `χ(c) = ξ(c)` and `δ^{1/2}(c) = δ_A^{1/2}(1) = 1`;
  covariance gives `h(x) = h(y)`. Hence `F(a) = h(s a)`, with `s` a section of `p`, is well
  defined. It is covariant for `M_A U_A` because `pT` and `U → U_A` are surjective, and it is
  invariant under `p(K_f ∩ K)`, which is open since `p` is open. Then `Φ F = f`.

The equivalence of the statement is the inverse of the one built from `Φ` with
`Representation.Equiv.mk`.

## Sources

Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de base stable*, Duke
Math. J. 61 (1990), pp. 525–526, and Li, *Some results on the unramified principal series of
p-adic groups*, Math. Ann. 292 (1992), Corollary 2.6, p. 754. The Lean proof follows the outline
above. It needs no Iwasawa decomposition, because the descended function is built pointwise on
fibres of `p`.
