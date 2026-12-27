# Comparing two evaluations of a recursive theta map

The motivation is Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VIII.1.5(1), p. 946, VIII.1.6(3)–(4),
p. 948, and VIII.2.2(1), pp. 957–958. Height multipliers and central
translations are propagated through the recursion for compact theta and
through stable subtraction. VIII.3.1(1)–(2), p. 961, also uses the
resulting stable terms in a finite endoscopic sum. This module gives a
linear comparison for these operations in the ordinary local setting.

## Data

For a compact system $K$ on a finite partially ordered family of test
spaces and a stable system $S$, `ThetaChange` consists of input operators
$d_i$ on tests and $t_i$ on ordinary orbital classes. They commute with
every compact map, including the class map on the diagonal. The predicate
`S.Intertwines S` requires a reindexing of the proper children preserving
coefficients and child labels such that $t$ sends lifts of transfers to
lifts of the corresponding transfers of the changed input.

Let $p$ project the output of the ordinary map to a vector space $V$ and
let $a,b$ be two linear forms on $V$. A typical pair consists of orbital
evaluations at a translated index and the original index. For a height
multiplier, the second form is the original evaluation multiplied by the
value of the multiplier at the projected height. Assume
$$
a(p\phi_i(d_i f))=b(p\phi_i(f)).
$$
This assumption concerns the original linear maps before any recursive
subtractions. It only compares two evaluations and requires no chosen
endomorphism of the output quotient.

## Propagation

`ThetaChange.compact_change` takes a row $\theta$ satisfying
`K.Recursion φ θ`. Lift the ordinary class to a test. The diagonal
relation identifies the changed class. Expand both sides by VIII.1.5(1),
move the linear maps inside the sums and apply induction on the lower
Levis using commutation with their compact maps. This gives
$a(p\theta_i(t_i x))=b(p\theta_i(x))$.

`WeightedCharacters.subtract_linear` in
[InnerStabilityProof](../../Local/WeightedCharacters/InnerStabilityProof.md)
commutes any output functional with stable subtraction by induction on the
dimension parameter. In `subtract_change` this gives
descent of the evaluated row from descent of the original row at the
proper children. `StableSystem.transport` then compares $b$ applied to
the original subtraction with the subtraction formed using $a$ on the
changed input. Combining the two arguments gives
`ThetaChange.stableTheta_change`. Stability at the top node is unnecessary
for this comparison on ordinary classes.

`stable_change` passes to a stable input class at a node where descent
holds. `endoscopic_change` and `ThetaChange.endoscopicTheta_change` apply
the identity term by term with the original coefficients, assuming descent
at the family nodes and compatibility of the transferred lifts. This is
the sum of stable terms in (1). For the exceptional principal expression
in (2), `EndoscopicFamily.principal_eq` already reduces the expression to
the projected ordinary row. The argument does not prove the initial
weighted character identities, matching of transfers, or stability.
