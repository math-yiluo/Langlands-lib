# Semilinear maps of the normalized Aubert complex

Internal construction of the operators \(\tilde X_J(\theta)\) and \(\tilde X_t(\theta)\) of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets
of classical groups* (arXiv:2410.13504), Appendix B, §B.4, after Cheng–Kaletha, *The Aubert and
Bernstein involutions for disconnected groups*, Lemma 2.7.1. The terms, transitions, degrees
and terminal quotients are those of [Complex](../General/Complex.md),
[Terminal](../General/Terminal.md) and [Naturality](../General/Naturality.md), indexed by the
set `s` of removed roots.

## Hypotheses

`FamilyTwist P M U` consists of a continuous automorphism `θ` of `G` and a bijection `a` of
the roots such that, for every `s`, `θ` maps `P s`, `M s` and `U s` onto `P (a s)`, `M (a s)`
and `U (a s)`. In the source, `θ` is an involution preserving the minimal parabolic and its
Levi, and `a` is its action on the relative simple roots; no involutivity is assumed in this
file except in the last section. The value map is a linear map `T : A → B` between smooth
representations of `G` with `T (A g v) = B (θ g) (T v)`. For a representation of
\(G\rtimes\langle\theta\rangle\), `T` is the action of `θ` and `A = B` is the restriction to
`G`.

## Terms

`valueMap` is `[v] ↦ [T v]` from the `U s`-coinvariants of `A` to the `U (a s)`-coinvariants
of `B`. It is well defined because `θ` maps `U s` into `U (a s)`. `valueMap_coefficient`
shows that it intertwines the normalized coefficient actions of `P s` and `P (a s)` along
`θ`. The half moduli agree by `closedHalfCharacter_transport` and
`closedInverseHalfCharacter_transport`, and the Levi projections by `projection_transport`,
all from [GroupTransport](../General/GroupTransport.md).

`termTransport` is smooth induction of this intertwining map followed by precomposition with
`θ⁻¹` (`precomposeSmoothInducedGroupEquiv`). By `termTransport_eval`, it sends `f` to
\(x\mapsto [T](f(\theta^{-1}x))\). For an involution this is the source formula
\(X_J(\theta)(f)(g)=\tilde\pi(\theta)(f(\theta(g)))\). It is semilinear for right translation
(`termTransport_representation`) and commutes with the canonical transitions
(`termTransport_transition`), checked on values and representatives. Hence the term maps form
a `DiagramTwist` of the normalized cut diagrams (`diagramTwist`), and `diagramTwist_app`
identifies its maps along an equality `a s = t` with `termTransport`.

## Degrees and terminal quotients

`degreeTwist k` is the signed degree map of [DiagramTwist](DiagramTwist.md). Its component at
`t` is `orientationSign a (a⁻¹ t)` times the term map from `a⁻¹ t` (`degreeTwist_apply`).
This is \(\tilde X_t(\theta)\) of the source, with the orientation lines written in
decreasing-wedge coordinates. It is semilinear along `θ` (`degreeTwist_representation`) and
commutes with the actual signed differentials (`degreeTwist_differential`). It therefore
preserves the incoming boundaries (`degreeTwist_boundary`) and descends to `terminalTwist` on
the terminal cokernels. That map is again semilinear along `θ`
(`terminalTwist_representation`), with `terminalTwist_projection` as its defining square.

## Naturality and the involution law

Let `φ : A ⟶ A'` and `ψ : B ⟶ B'` be smooth morphisms with `ψ ∘ T = T' ∘ φ`. Then the actual
degree and terminal maps of `Naturality` commute with the twisted maps
(`degreeMap_degreeTwist`, `terminalMap_terminalTwist`). `termMap_eval` computes the actual
normalized functor on values, `[v] ↦ [φ v]`.

`degreeTwist_degreeTwist` assumes that `θ` and `a` are involutions and that `S : B → A` is
semilinear along `θ` with `S ∘ T = id`. Then the degree map of `S` inverts that of `T`.
On terms, the two value maps compose to the identity on representatives and the two
precompositions to \(\theta^{-2}=1\). The orientation signs cancel by the involution law of
[DiagramTwist](DiagramTwist.md).

No exactness, irreducibility or character statement is made in this file.
