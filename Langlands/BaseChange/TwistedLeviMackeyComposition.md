# Composition of the descent operators

The descent operator for a proper refinement `C` of the block shape `B` sends a
distribution `d` on the proper induced span to `d ∘ (L C ∘ CT C)`. Here `CT C`
transfers induction and `L C` is the Jacquet lift. This module shows that the
product of two descent operators is a sum of descent operators.

The private lemma `relInduced_comp_comp_eq_sum` works on one generator, the twisted trace of
the relative induction of an admissible irreducible pair from a standard Levi
inside `B`. Descent to `D` turns this trace into the twisted trace of the relative
induction of the unnormalized relative Jacquet module along `D`. That module is
admissible and of finite length. The geometric expansion of descent to `C` is taken
at the universe of the relative induced function model. It writes the result as a
sum over the source refinements `R i` of `D`. Each term is the induced trace of the
further relative Jacquet module. Transitivity of relative Jacquet modules
identifies each term with descent of the original generator to the refinement
`D.further (R i)`.

`leviDescent_mul_eq_sum` extends this identity to the whole proper induced span by
linearity. On every distribution in the span, `T C * T D` equals
`∑ i, T (D.further (R i))`. `leviDescent_mul_mem_span` concludes that `T C * T D`
lies in the linear span of the descent operators. This is the compositional
closure part of the Mackey relations.

The argument follows the composition of Jacquet descents in Rogawski (1988),
*Trace Paley–Wiener theorem in the twisted case*, Lemma 8.2(b). It also follows
Bernstein–Deligne–Kazhdan (1986), *Trace Paley–Wiener theorem for reductive
p-adic groups*, §5.5. The proof uses the unnormalized relative functors on the given
Levi products.
