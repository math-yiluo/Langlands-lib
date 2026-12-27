# Assembling Levi integrals into Hecke tests

Arthur, *A stable trace formula I*, §1, (1.7), uses restriction from
ambient Hecke tests to invariant tests on the Levi. The adjoint in
(1.9) enters the unipotent comparison in §2, (2.8).
`LeviConstantHeckeStatement` treats the construction of Hecke functions
from the component integrals of `LeviParabolicFactors` before taking any
invariant quotient.

A set $s$ of global Levi indices specifies the formulas to use. Each
$i\in s$ determines a tuple $j_i$ of local indices. On the corresponding
component of the Levi height domain write $F_i(f,a)$ for the normalized
integral `Integration.value` with the given measures and radical cells
input. `Integration.AgreesOn` requires equality of the two integral
values for every ambient test whenever $(j_i,a)=(j_{i'},a')$ as points
of the disjoint union and $i,i'\in s$.

Assume the support, smoothness and finite compact type statements for the
integral. The ambient test space must be contained in the specified Hecke
space, and the Levi test space must equal its specified Hecke space.
`CompatibleAt` is required for each selected index. Under these hypotheses
agreement is equivalent to existence of a unique complex linear map $C$
from ambient tests to Levi tests satisfying `Integration.RepresentsOn`,
namely
$$
 C(f)(j_i,a)=F_i(f,a)\quad(i\in s),\qquad
 C(f)(j,a)=0\quad(j\notin\{j_i:i\in s\}).
$$
A singleton gives extension by zero from one component. Taking all global
indices covers the local tuples by `GlobalKGroup.onto`.

The local conditions on a Hecke test pass component by component, and
finiteness of the local index set allows a compact bound on the whole
disjoint union. Absolute convergence gives linearity. Identifying these
representatives with a prescribed `LeviInduction.constantTerm` requires
additional information on the induction relation.
