# Multipliers under endoscopic subtraction

Arthur, *A stable trace formula III*, §4, pp. 49–53, separates the
infinitesimal characters on the endoscopic and stable sides. The module
proves the scalar law and limit for `DiscreteInduction.Diagram` and the
recursively defined slices of `Diagram.Parameters`. The grouping $p$ at
a given site can be any map into a common label space.

## Transfer of realizations

`Lifted` relates two projected adelic tests for a given scalar function
$b$ on labels. It requires a realization on ambient lifts at this site.
At each proper link the classes of the two transfers must have lifts
related by the same construction, using the shifted radius and composing
$p$ with the parameter map for that link. `SliceNull` is required for the
lower residual slices so that the auxiliary tests can be changed within
their classes.

`lifted_of_commute` constructs the relation by induction on rank under
one-step hypotheses. A class of allowed groupings is closed under the
parameter maps. For these groupings assume the local scalar law, lower
nullity and commutation of the projected actions with transfer modulo
the auxiliary kernel. At the child one can then use the representative
of the initial transfer and its image under the auxiliary action.

## Induction and selection

`Lifted.trace_eq` follows from the adelic scalar law on the ordinary
slice. `Lifted.residual_eq` uses induction on the compatible realizations.
In each proper term, `SliceNull.congr` permits the chosen lifts and the
induction hypothesis extracts the common scalar $b(\omega)$. Factoring
it through the sum over proper classes and subtracting gives the result.
`Lifted.proper_eq` and `Lifted.endoscopic_eq` follow by subtraction and
the quasisplit case distinction.

`residual_limit` and `difference_limit` apply the summable expansion
argument to the residual and to the endoscopic trace minus the ordinary
trace. For each positive power the two tests must satisfy `Lifted` with
the transformed scalar. Only nonzero original slices of the corresponding
expression need the real strip bound. This argument requires no common
finite set of active proper classes as the powers vary. The results are
conditional on the stated realization and strip hypotheses.
