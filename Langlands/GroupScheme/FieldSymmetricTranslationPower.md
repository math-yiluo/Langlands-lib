# The symmetric translation power identity over an arbitrary field

`exists_symmetricTranslationPower_of_field` states the following. Let `k`
be a field and `G` a group scheme over `Spec k`. Let `A` be a separated,
geometrically integral scheme locally of finite type over `k`, with a
`k`-morphism `i : A → G` and rational points `e` and `a` of `A` such that
`i(e)` is the unit of `G`. Let `X` be a smooth, quasi-compact and
quasi-separated `k`-scheme, `v : X → G` a `k`-morphism and `L` a line bundle
on `G`. Let `t` be right translation of `G` by the rational point `i(a)`, and
put

`L₊ = (t ∘ v)^* L`, `L₋ = (t⁻¹ ∘ v)^* L`, `L₀ = v^* L`.

Then there is `n > 0` with an isomorphism

`L₊^{⊗n} ⊗ L₋^{⊗n} ≅ L₀^{⊗(n+n)}`.

The proof extends scalars to an algebraic closure `K` of `k`. The base
change `A_K` is integral by geometric integrality, and `X_K` is smooth and
quasi-compact over `K`. The rational points `e` and `a` give rational points
of `A_K`, and the first still maps to the unit of `G_K`. Right translation
of `G_K` by the image of the second, and its inverse, lie over `t` and `t⁻¹`.
The class identity
`symmetricTranslationClass_of_algebraicallyClosed_of_quasiCompact`
over `K` therefore gives an isomorphism of the pullbacks of `L₊ ⊗ L₋` and
`L₀ ⊗ L₀` to `X_K`. The algebraic-extension comparison
`exists_pos_tensorPow_iso_of_algebraicFieldExtension` gives an isomorphism
of some common positive tensor powers of `L₊ ⊗ L₋` and `L₀ ⊗ L₀` on `X`.
Distributing the power over the tensor factors gives the stated
isomorphism.

This is the symmetric evaluation of the square theorem in Raynaud,
*Faisceaux amples sur les schémas en groupes et les espaces homogènes*,
LNM 119 (1970), Chapter IV, Theorem 2.6 and §3.3.
