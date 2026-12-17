# Fixed dual tori under passage to the simply connected cover

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.7
(pp. 157–158), passes from the ordinary comparison to the stable one by
induction. The parameter quotient and the indices on p. 136 depend on
Galois fixed points. This lemma isolates the integral lattice issue in
comparing them for the trivial initial datum.

Let \(Y\) be the cocharacter lattice of a based reduced root datum and
\(Q^\vee\subset Y\) its coroot lattice. A finite group acts by automorphisms
of the datum preserving the base. Then restriction
\[
  \operatorname{Hom}(Y,\mathbb C^\times)^\Gamma
    \longrightarrow \operatorname{Hom}(Q^\vee,\mathbb C^\times)^\Gamma
\]
is surjective and preserves every coroot value. The finite group models
the image of the based Galois action. The based hypothesis applies to the
initial datum. The lattice on the right stays the same when selecting
subsystems of its roots.

`CorootSystem` records the fixed subgroup and the evaluation maps. Its
`center R` cuts out the simultaneous kernel on \(R\) in that subgroup.
For the original lattice fixedness uses `dualAction`. For the cover it
is written on all coroots, which generate \(Q^\vee\). The map equality
in `FixedDualStatement` concerns the full fixed tori. The evaluation
identity makes it applicable after imposing any set of these kernel
conditions, including those for an induced group.
