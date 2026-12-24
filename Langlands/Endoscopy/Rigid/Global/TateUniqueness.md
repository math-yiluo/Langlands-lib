# The simultaneous class is determined by its components

`Index.TateComponents.tateClass` is the degree-two class of the
simultaneous lift in the full idèle version of Tate's diagram in
Kaletha, *Global rigid inner forms* (2018), §3.1. The theorem
`tateClass_eq` identifies it with the class of every normalized
representative having the prescribed global and local component classes.
The global test may use any one place $b$ in $S_E$. The local tests
are at the chosen lifts of all places in $S$.

For a cocycle $c$ with values in `TateValue`, write $L_c$ for Shapiro
induction of its local components on the separate orbits. At $w$ in
the orbit of $v$, `adjustEntry` evaluates `TateSection.adjust` for $c$
at the coordinate $w$. The inverse of the chosen representative of
$w$ carries $w$ to the chosen lift of $v$. Thus evaluating the
adjustment identity gives $c_w=(\partial B_c)_w(L_c)_w$, where $B_c$
is `adjustEntry` and the differential uses the action shifting places.

For two representatives $c,d$ with equal component classes, choose a
comparison cochain on the global idèle classes and one for each local
idèle cocycle. The latter induce a cochain $T$ comparing $L_c,L_d$
by `TateSection.two_congr`. Multiplication of the three differential
identities gives the comparison $B_c T/B_d$ for the idèle entries.
The correction in `TateComparison.class_eq` then produces equality of
the middle classes. Applying this to `TateComponents.lift` proves
`tateClass_eq`.

`TateComponents.finiteClass` applies the finite rigid construction to
the lift for an admissible index. Using `TateCocycle.finiteClass_congr`,
`finiteClass_eq` proves the same independence for this class. This
construction allows arbitrary compatible input classes.
