# Line-bundle classes of inverse translations over an algebraically closed field

Let `k` be an algebraically closed field and `G` a group scheme over
`Spec k`. Let `A` (the parameter scheme) be a separated integral scheme
locally of finite type over `k`, with a `k`-morphism `i : A → G` and
rational points `e` and `a` of `A` such that `i(e)` is the unit of `G`.
Let `X` be a smooth `k`-scheme, `v : X → G` a `k`-morphism and `L` a line
bundle on `G`. Let `t` be right translation of `G` by the rational point
`i(a)`, so `t⁻¹` is right translation by `i(a)⁻¹`. Both theorems state the
identity

`[(t ∘ v)^* L] · [(t⁻¹ ∘ v)^* L] = [v^* L]^2`

in the group of isomorphism classes of line bundles on `X`.

## Geometrically connected pointed test schemes

`symmetricTranslationClass_of_algebraicallyClosed` assumes that `X` is
geometrically connected over `k` and has a rational point `z`.

Let `j = ι ∘ i` be `i` followed by inversion of `G`. The translation family
is the morphism `A × A × X → G`, `(p, q, x) ↦ v(x) · (i(p) · j(q))`. Write
`F(s)` for the class of `(r_s ∘ v)^* L`, where `r_s` is right translation by a
rational point `s` of `G`. The fibre of the translation family over the
rational points `p` and `q` pulls `L` back to the class `F(i(p) · j(q))`. The
four-fibre identity
`parameterFibreClass_div_eq_of_algebraicallyClosed`, applied with both
parameter schemes equal to `A`, the points `e` and `a` in each variable and
the point `z` of `X`, gives

`F(i(a) · j(a)) / F(i(e) · j(a)) = F(i(a) · j(e)) / F(i(e) · j(e))`.

Since `i(e) = 1` and `j(q) = i(q)⁻¹`, this reads
`F(1) / F(i(a)⁻¹) = F(i(a)) / F(1)`. Right translation by the unit is the
identity, so `F(1)` is the class of `v^* L`, and the identity follows.

## Quasi-compact test schemes

`symmetricTranslationClass_of_algebraicallyClosed_of_quasiCompact` assumes
instead that `X` is quasi-compact over `k`, with no connectedness or
rational point. The scheme `X` is Noetherian and its stalks are domains,
so its integral components form a cover by pairwise disjoint opens. Each
component is integral and smooth over the algebraically closed field `k`,
so it has a rational point, and a smooth connected scheme with a rational
point is geometrically connected. The pointed theorem applies on each
component, and classes that agree on every member of a disjoint open
cover are equal.

This is the symmetric specialization of the square comparison in
Raynaud, *Faisceaux amples sur les schémas en groupes et les espaces
homogènes*, LNM 119 (1970), Chapter IV, Theorem 2.6 and §3.3.
