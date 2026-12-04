# Smooth fixed subgroups of finite actions of invertible order

`FiniteFixedSubgroupSmoothStatement` concerns a smooth affine group scheme
\(H\) over a Noetherian ring and an action of a finite group \(\Theta\) whose
order is a unit. The functor of simultaneous fixed points is represented
by a closed smooth subgroup of \(H\).

Finite intersection of the endomorphism equalizers constructs the closed
representative. `smooth_of_isFixedPointRepresentation` applies square-zero
averaging to that representative. Representability also identifies any
other representative with this closed subgroup.

The module also shows that a split subtorus of \(H\) fixed by the action
factors as a closed split subtorus of a connected reductive open subgroup
of the fixed representative over a field. The torus first factors through
the fixed functor. Its connected image through the identity then lies in
the identity component, which is the given connected open subgroup.

The fixed-scheme assertions are Kaletha–Prasad, *Bruhat–Tits Theory: A
New Approach* (2023), Proposition 2.11.5(1)–(2), printed p. 132, for the
constant group of \(\Theta\). Its geometric fibres are finite groups of
invertible order, hence linearly reductive. The Lean proof does not use
that proposition. It represents the fixed functor by finite intersection
of equalizers, and proves smoothness by square-zero averaging over
\(\Theta\) with `smooth_of_isFixedPointRepresentation`. Prasad–Yu, *On
finite group actions on reductive groups and buildings*, Proposition 1.1,
printed pp. 547–549, uses the analogous vanishing of coprime cohomology
on successive congruence quotients. The factorization uses the identity
component as in Kaletha–Prasad §12.2.3(1), printed p. 440.
