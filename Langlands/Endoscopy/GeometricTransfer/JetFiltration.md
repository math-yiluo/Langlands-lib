# Lifting local solutions by the Levi filtration

The localization argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.9(1)–(2), p. 139, uses the filtration of I.4.12, pp. 96–97. The degree for a pair in the application is the dimension of the split component of its Levi. `Diagram.JetFiltration` states the graded hypotheses in terms of representatives, so the lifting argument can work directly with tuples.

For each extended pair $i$, let $p_i$ be the localization of its stable test quotient. For a tuple $y$ of global elliptic tests and an occurrence $a$ of $i$, write $y_a$ for `atPair a y`. `localSolutions` consists of tuples whose irrelevant, residual and common equations vanish after applying their respective localizations. `localStep n` requires $p_i(y_a)=0$ at every occurrence of degree at least $n$. Thus `localStep (n + 1)` allows terms up to degree $n$.

The graded hypotheses specify the cuspidal subspaces and require the following properties.

* The automorphism average preserves each cuspidal subspace and each localization kernel.
* For a local solution of degree at most $n$, every degree $n$ coordinate has a cuspidal representative modulo the localization kernel.
* Any invariant cuspidal family at degree $n$ extends to a global simultaneous tuple vanishing in higher degrees.

`solution_atPair` combines the residual and common equations. All occurrences of a pair have the same localized coordinate, equal to that of the average at any one occurrence. Given coverage of the pairs, `lift_at_degree` chooses one occurrence and averages a cuspidal representative. This gives an invariant global representative for all occurrences. `lower` extends these representatives simultaneously and subtracts the elliptic projection, killing the degree $n$ terms while leaving all higher terms zero locally. Subtraction preserves the local equations because every global simultaneous tuple solves them. Induction in `lift_step` ends at degree below zero, when every top coordinate vanishes locally. Finiteness of the pair set bounds the degrees, so `lift` applies to every local solution.

`local_image` deduces the local transfer image from the global projected image and commutation with localization of transfer and of the equations. It lifts through the surjective product localization and applies `jet_local_image`. The geometric verification of the graded hypotheses and the determination of the global image are separate inputs.
