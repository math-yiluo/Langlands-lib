# Extending characters agreeing on an intersection

Let `A` be a commutative group with subgroups `B` and `N`, and let `θ`, `χ` be
circle-valued characters of `B` and `N` which agree on `B ∩ N`.

## Statements

* `CharacterGluing.exists_extension_of_agree`: there is a character `Λ` of
  `A` restricting to `θ` on `B` and to `χ` on `N`.

It is used to prescribe a character of `Eˣ` on the image of `Fˣ` and on a
congruence subgroup at once, for the inducing character on `GL_m(E)` in the
auxiliary construction of Henniart–Herb, *Automorphic induction for GL(n)*,
Appendix A.1 (printed pp. 185–186).

## Proof

`B ⊔ N = B N` since `A` is commutative, and `θ`, `χ` glue to a character of
`B N` with `(b n) ↦ θ(b) χ(n)` (`CharacterGluing.exists_char_of_mul`, the
conjugation conditions being trivial). The circle is divisible, so this
character extends to `A` (`Plancherel.exists_circle_character_extension`).
