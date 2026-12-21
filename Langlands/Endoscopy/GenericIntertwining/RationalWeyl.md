# Weyl integrals on rational points

`RationalWeyl.datum` takes a cocharacter over a nonarchimedean local field
to the parabolic, Levi and unipotent radical on rational points.
`lift` takes an element conjugating the centralizer functors to a lift
between such data. For connected reductive groups `compact_containment`
places every compact subset of the radical in a compact subgroup.

For a lift with representative $a$ from $\chi$ to $\psi$, write
$\alpha=a\chi a^{-1}$. If $\alpha$ and $\psi$ have the same centralizer
functor, `closedComplement` decomposes the target radical as

$$
N_\psi=(N_\psi\cap N_\alpha)(N_\psi\cap N_{-\alpha}).
$$

The first factor is the kernel used for the quotient integral. Conjugation
of dynamic unipotent subgroups identifies it with the intersection shown.
Both factors are closed. Injectivity and surjectivity of
`commonLeviRadicalChart` give disjointness and the factorization.

For a second lift with representative $b$ to $\xi$, use
$\beta=b^{-1}\xi b$ in the middle frame. Under `IsDistanceAdditive` for
$(\alpha,\psi,\beta)$, `kernel_le` places the composite kernel inside
the second kernel. It applies the radical inclusion to a point transported
by $b^{-1}$, accounting for the representative discrepancy by
`LiftProduct.mem_moved`. With common centralizer functors,
`complement_le_overlap` uses `firstComplement_le_target` to put the
first complement inside the pullback of $N_\xi$.

These are geometric lemmas derived for the intertwining integral and
its factorization in AGIKMS, arXiv:2410.13504v3, §1.7 pp. 23–24 and
§2.3 p. 41. They do not assert convergence or choose Haar scales.
