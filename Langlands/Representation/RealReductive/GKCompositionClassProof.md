# Computing the class by successive quotients

`gkCompositionClass` proves `GKCompositionClassStatement` directly from the
presentation of the Grothendieck group. The application to generation by basic
modules is motivated by Clozel–Delorme, *Le théorème de Paley-Wiener invariant
pour les groupes de Lie réductifs. II* (1990), §5.2, printed p. 212, where the
centre is compact. This algebraic argument works without that restriction.

The inclusion of a stable subspace and the quotient map preserve admissibility
in the required directions. To carry the two chain conditions to a submodule,
map its stable subspaces into the ambient space along the injection. For a
quotient, take inverse images along the surjection. Both operations preserve
strict inequalities, so either kind of strict chain would give a corresponding
chain in the original module. This proves admissibility and finite length for
every successive quotient. When $U$ is covered by $V$, viewing $U$ inside $V$
gives a submodule covered by the top of the stable lattice of $V$. The quotient
by this submodule is irreducible by `isIrreducible_of_covBy_top`.

For $U\leq V$ the inclusion and projection form a short exact sequence, giving
$[V/U]=[V]-[U]$. The zero module has class zero by applying additivity to a
sequence of three zero modules. The top submodule is equivalent to the original
module. Expanding the sum of all submodule classes once at the first index and
once at the last shows that the sum of successive differences is the original
class, also when the series has length zero.
