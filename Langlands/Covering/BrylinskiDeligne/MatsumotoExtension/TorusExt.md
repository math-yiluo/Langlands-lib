# Central extensions of the torus with lifted coroots

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.TorusExt` separates the
data of a torus cover from its Weyl operators. A `TorusExt b K A` has the fields of a
`TorusCover` (module `TorusCover`) except the operators, their braid relations and the torus
part of Matsumoto's Lemma 7.2(b) (`θ_σ(h̃_β(u)) = h̃_α(u)` when `σ β = α`):

- the group `H`;
- the central injective inclusion `incl` of `A`;
- the surjective projection `proj` to the characters, with kernel `A`;
- the lifts `lift i u` of the simple coroot elements, with Steinberg cocycles `cocycle i`;
- the commutation rule `lift_comm`.

These data determine the operators `θ_α(z) = h̃_α(α(z)⁻¹) z` (`reflFun`, `reflAut`), the field
`refl` of a `TorusCover`. On a lift, `θ_α(h̃_β(t)) = h̃_α(t^{-⟨α, β^∨⟩}) h̃_β(t)`. They play the
role of the inverses `θ_α⁻¹` of Matsumoto's operators (*Sur les sous-groupes arithmétiques des
groupes semi-simples déployés*, Lemma 6.5(a), printed p. 38, where
`θ_α⁻¹(h̃_β(t)) = h̃_β(t) h̃_α(t^{-⟨α, β^∨⟩})`, and Lemma 6.7(d), printed p. 40, where the
left operator `λ_α⁻¹` conjugates the torus through `θ_α⁻¹`). The correction factor is on the
left here and on the right in the source; the two products differ by a central factor, which
need not be trivial. The page of `TorusCover` gives the comparison in detail. The module proves two criteria for the remaining axioms, which
the concrete torus covers of `BilinearModel` and `SymplecticModel` use.

## The operators

- `rootValue_reflectChar`, `reflectChar_corootChar`, `rootValue_prod_corootChar`: the
  reflection `χ ↦ χ ∘ s_i` of characters sends root values at `j` to root values at `s_i(j)`
  and coroot characters of `j` to those of `s_i(j)`. A product of coroot characters has root
  value `∏ t_d^{⟨α_i, α_d^∨⟩}`.
- `reflFun E i z = h̃_i(α_i(z)⁻¹) z` is multiplicative (`reflFun_mul`). The commutation rule
  moves `z` past the second lift, and the root values multiply. So it is a monoid
  homomorphism (`reflHom`).
- `reflHom_bijective`: it is bijective.
  - Injectivity: if `h̃_i(m⁻¹) z = 1` with `m = α_i(z)`, then `z = h̃_i(m⁻¹)⁻¹` has root value
    `m²`, so `m = m²` and `m = 1`.
  - Surjectivity: `w` is the image of `incl(c_i(m, m⁻¹))⁻¹ h̃_i(m⁻¹) w`, where
    `m = α_i(w)`.
- `reflAut E i` is the resulting automorphism. `reflAut_apply` is its defining formula. It
  fixes `A` (`reflAut_incl`) and covers the reflection of characters (`proj_reflAut`).

## Words

`wordAut E l` is the product of the operators along a word `l`; `wordAut_cons` and
`wordAut_nil` unfold it. It fixes `A` (`wordAut_incl`).

- `rootValue_proj_wordAut`: root values of images are root values at `w⁻¹(j)`, with
  `w = wordPerm b l`.
- `proj_wordAut_lift`: the image of `h̃_j(v)` lies over the coroot character of `w(j)`.
- `braidSection_eq_wordAut`: the braid section of the operators is the word product along the
  chosen reduced word.

## The braid relations from the lifts

`eq_of_eq_on_lift` says that two endomorphisms of `H` agreeing on `A` and on all lifts are
equal, when the simple coroots span the cocharacter lattice. Every character is a product of
coroot characters (`char_eq_prod_corootChar`), so the subgroup where the two maps agree
projects onto the characters, and it contains the kernel `A`.

`satisfiesBraidRelations_of_lift` reduces the braid relations of the operators to the
equality of the two alternating words of length `braidLen b a c` on the lifts `h̃_γ(u)`.

## The torus part of Lemma 7.2(b) from an odd pairing

Both statements assume that the operators satisfy the braid relations (the hypothesis
`hbraid`), so that `θ_σ = braidSection b reflAut σ` is multiplicative along reduced products.

- `braidSection_mul_reflAut`: if `σβ = α` for simple roots, then `θ_σ θ_β = θ_α θ_σ`. Indeed
  `σ s_β = s_α σ`, the lengths add on both sides, and the braid section is multiplicative
  along reduced products.
- `braidSection_lift_of_odd`: if moreover `β` has an odd pairing `⟨α_β, α_d^∨⟩ = 2k + 1` with
  some simple coroot, then `θ_σ(h̃_β(u)) = h̃_α(u)` for all `u`. Apply the previous identity to
  a point `z` over `h_d(u⁻¹) h_β(u⁻¹)^{-k}`, whose root value at `β` is `u⁻¹`. The root value
  of `θ_σ(z)` at `α` is the same (`rootValue_proj_wordAut`), and comparing the two sides of
  `θ_σ(θ_β z) = θ_α(θ_σ z)` gives `θ_σ(h̃_β(u)) = h̃_α(u)`.

`TorusExt.toTorusCover` builds a `TorusCover` from a `TorusExt` together with the braid
relations and the torus part of Lemma 7.2(b), taking `reflAut` as the operators.
