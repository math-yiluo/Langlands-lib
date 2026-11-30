# Vertical comparison in groups of line-bundle classes

The results are stated in the group of isomorphism classes of line
bundles, with pullback homomorphisms between these groups.

## Local affine schemes

`isoClass_eq_one_on_localSpec` states that every line-bundle class on
the spectrum of a local ring is trivial. A trivializing open around the
closed point contains every point, since every point specializes to the
closed point.

## The common setting

The two comparison theorems share the following hypotheses. Let `R` be a
domain with fraction field `K`. Let `X` and `Y` be integral locally
Noetherian schemes whose stalks are unique factorization domains, and
let `Y` be quasi-compact and quasi-separated. Let `q : Y → X` be flat,
geometrically integral and universally open, and let `s` be a section of
`q`. Let `p : X → Spec R` send the generic point of `X` to the generic
point of `Spec R`, and let the composite `Y → Spec R` be quasi-compact
and quasi-separated. Write `Y_K` for the base change of `Y` along
`Spec K → Spec R`.

## Comparison with the section

`eq_pullback_section_of_fractionField` states the following. If a class
`c` on `Y` becomes trivial on `Y_K`, then `c` equals the class `q^*(s^* c)`
pulled back from its restriction along the section.

The proof uses `exists_principalOpen_trivial_of_fractionField_trivial` to
spread the trivialization of a representing line bundle over `Y_K`. The
result is a trivialization on a principal open of `Y`, defined by an
element of `R` and containing every point over the generic point of
`Spec R`. Since `p` preserves generic points, this open contains every
point of `Y` over the generic point of `X`. The vertical line-bundle
comparison `VerticalLineBundle.nonempty_iso_pullback_section` then gives
the isomorphism with the pullback from the section.

## Comparison of two sections

`equal_section_classes_of_fractionField_parameterClass` assumes moreover
that `R` is local. Let `a` be a second section of `q`, let `r : Y → V` be a
morphism to a scheme `V`, and let `m` be a class on `V`. Suppose the
parameter values of both sections factor through `p`. That is, there are
morphisms `b, d : Spec R → V` with `r ∘ a = b ∘ p` and `r ∘ s = d ∘ p`.
If `c` and `r^* m` have the same restriction to `Y_K`, then the classes
`a^* c` and `s^* c` on `X` are equal.

The quotient `c / r^* m` is trivial on `Y_K`. By the previous theorem it
is pulled back from `X` along `q`, so its evaluations at `a` and `s`
agree. The class `r^* m` evaluates at either section to a class pulled
back from `Spec R`, which is trivial by the first result.

This is the comparison along sections in Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), §6.3, Lemma 2, printed pp. 150–151.
