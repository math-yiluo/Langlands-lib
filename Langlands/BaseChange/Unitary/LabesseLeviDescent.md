# Labesse's descent to the Levi from a boundedness criterion

This module proves the group-theoretic core of Lemmas 1 and 2 of Labesse's
paper. They show that a (twisted) conjugation between two elements of
`(K ∩ M) t` is effected by an element of the Levi subgroup `M`. The statement
`LeviDescent` used here is defined in `SaturatedOrbitMass`.

`BoundedConjugatesInLevi M t` is the boundedness criterion: every element `y`
whose conjugates `t^k y t^{-k}` and `t^{-k} y t^k`, for all natural `k`, lie in
one compact set belongs to `M`.

`leviDescent_id_of_bounded` is Lemma 1 for ordinary conjugation. Suppose
`K ∩ M` is compact, `t` commutes with every element of `M`, and the boundedness
criterion holds. Let `y⁻¹ (m₁ t) y = m₂ t` with `m₁, m₂ ∈ K ∩ M`. Then
`y⁻¹ m₁^k t^k y = m₂^k t^k` for every `k`. Hence
`t^k y t^{-k} = m₁^{-k} y m₂^k` and `t^{-k} y t^k = m₁^k y m₂^{-k}` lie in the
compact set `(K ∩ M) y (K ∩ M)`, and therefore `y ∈ M`.

For the twisted case, let `σ` be an automorphism preserving `M` in both
directions, and let `u` be central in `M`. `commute_mulAut_pow_apply` shows that
every translate `σ^d(u)` is again central in `M`. `orderedNorm_mul_central`
gives `N_d(m u) = N_d(m) N_d(u)` for `m ∈ M`, where `N_d` is the ordered norm
`orderedNorm σ d`, the product of the translates `σ^i(x)` for `i < d` in
increasing order.

`leviDescent_of_orderedNorm` is Lemma 2. Suppose `σ^l = 1`, `σ` preserves
`K ∩ M`, and `LeviDescent` holds for ordinary conjugation at `N_l(u)`. Then
`LeviDescent` holds for `σ`-twisted conjugation at `u`. Indeed, a twisted
conjugation `y⁻¹ (m₁ u) σ(y) = m₂ u` gives, on taking ordered norms, the ordinary
conjugation `y⁻¹ (N_l(m₁) N_l(u)) y = N_l(m₂) N_l(u)`, whose components
`N_l(m₁)` and `N_l(m₂)` lie in `K ∩ M`.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed p. 521, Lemmas 1 and 2.
`labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
