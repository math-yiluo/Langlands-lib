# The equivariant recursion on orbital quotients

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.6 (pp. 197–198), fix Haar measures and define the invariant weighted
integral recursively. `weightedDifference` is the step
$$
 J_M^G(\gamma,\omega,f)-\sum_{M\subseteq L\subsetneq G}
 I_M^L(\gamma,\omega,\phi_L(f)).
$$
Use a chart for the twisted space with acting group `G`. The tests are
Schwartz–Bruhat functions. `V` is the source vector space, intended for
geometric distributions on the twisted Levi with measures fixed. `J` is the
modified weighted distribution and `φ` consists of the weighted character
maps with values in the proper Levi quotients. Each `L l` represents the
almost compact tests of that Levi with its orbital forms. The lower integrals
`I l` must act on these quotients. The group, character and normalization
enter through these inputs and the orbital forms of `O`.

`equivariantWeighted` takes the induced linear map to the dual of
`O.compact.Q`. Its kernel hypothesis expresses the descent to this
quotient. The construction takes the modified integrals, weighted character
maps, lower integrals and kernel condition as inputs.

`FiniteHeights` means the distribution on compact tests depends on only
finitely many slices of the height chart. This allows finite linear
combinations of distributions supported at individual heights.
`FiniteComponents` imposes the corresponding dependence on the almost compact
orbital quotient. `ExtendsWeighted` requires agreement on compact classes
and this finiteness for every input distribution. The finiteness condition
concerns height, which is weaker than support on a specified conjugacy class.
