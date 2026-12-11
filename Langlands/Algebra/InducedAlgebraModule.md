# Induction along a map of algebras

For algebras `B` and `A` over a commutative ring `C`, let `i : B →ₐ[C] A`
and let `d` be an action of `B` on a `C`-module `E`. The induced module
`Langlands.Algebra.InducedAlgebraModule.Space i d` is the balanced tensor
product `A ⊗[B] E`, where the right `B`-action on `A` is multiplication
through `i`. The construction takes the ordinary tensor product over
`C` and quotients by the `C`-span of

$$
(a\,i(b)) \otimes e - a \otimes d(b)e.
$$

Left multiplication on the first factor preserves the relations,
since left multiplication by `x` replaces `a` by `x a` in each
generator. Thus it descends to an algebra action on the quotient.
The map `generator` sends `e` to the class of `1 ⊗ e`. Acting on
these classes yields the pure tensor classes, which determine linear
maps out of the induced module.

This is the balanced tensor construction used for enveloping algebra
induction. Wallach, *Real Reductive Groups I* (1988), §3.9.7, printed
pp. 101–102, uses it for the enveloping algebra and the compact
convolution algebra. Here the inducing module is any `B`-module
realized by a `C`-algebra action.
