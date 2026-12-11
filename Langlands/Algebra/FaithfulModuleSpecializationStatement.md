# Nilpotence after specialization of a faithful finite module

`Langlands.FaithfulModuleSpecializationStatement` concerns a commutative ring
`C`, a `C`-algebra `A`, and `C`-modules `J` and `V`, with `J` finitely
generated. Suppose `A` acts faithfully on `J` and both actions are given by
`C`-algebra maps to their respective rings of `C`-linear endomorphisms. An
ideal `I` of `C` acts by zero on `V`. If a power of `a ∈ A` carries `J` into
`I • J`, the action of `a` on `V` is nilpotent.

This is a consequence of the finite-module form of the Cayley–Hamilton
theorem in Matsumura, *Commutative Ring Theory*, Theorem 2.1, as formalized
in Mathlib. It gives a monic polynomial for the indicated power of `a` on
`J`, with all coefficients below the leading degree in `I`. Faithfulness
transfers the polynomial relation to `A`. Specializing the relation to `V`
leaves only the leading power.
