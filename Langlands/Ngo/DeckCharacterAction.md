# Action of the cameral deck group on characters

Let \(P\) be a root datum with character lattice \(M\) and Weyl group \(W\).
For a group homomorphism \(a:\Theta\to\operatorname{Aut}(P)\), the action
`weylAction a` of \(\Theta\) on \(W\) is conjugation through \(a\).
The homomorphism `deckCharacterAction a` acts on \(M\) by

\[
  (w,\theta)\chi = w\bigl(a(\theta)\chi\bigr),
  \qquad (w,\theta)\in W\rtimes\Theta.
\]

The order of the two factors comes from `weylLift` in
[`WeylAction`](WeylAction.md). This is the character action associated
to the semidirect product in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §1.3.6, pp. 11–12, and the twisted torus of §1.4.4, formula
(1.4.5), pp. 13–14. Here the construction works for any \(a\). It makes
no assertion that a particular cover realizes this action.

Lean composes `weylLift` with the weight equivalence of an automorphism
of \(P\). Multiplicativity follows from the product law for the lift and
composition on weights. Substitution of the identity in either factor
gives `deckCharacterAction_inl` and `deckCharacterAction_inr`.
In particular `deckCharacterAction_comp_inl` identifies the restriction
as a homomorphism with `Local.characterAction P` from
[`Local.CameralArc`](Local/CameralArc.md). The induced action on the
dual of the scalar extension of \(M\) uses the inverse on characters,
as in `Local.lieAction`.
