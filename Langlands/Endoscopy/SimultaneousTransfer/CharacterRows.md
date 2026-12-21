# Character separation for a matching locus

This is a sufficient criterion for the [regular inversion block](RegularBlock.md)
used in the finite transforms of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, I.4.9 (4)–(5), pp. 91–92.

`LocalFamily.CharacterRows` takes a finite abelian group $A$, a row $r_χ$
for each complex character $χ$ of $A$, equality of their matching loci,
and a bijection $c$ from the rational representatives for the trivial row
to $A$. Write $D_χ(i)$ for the extended transfer factor in row $r_χ$ at
representative $i$. The required formula is

$$D_χ(i)^{-1}D_χ(k)=χ(c(k)-c(i)) D_0(i)^{-1}D_0(k).$$

This leaves the common scalar in each row free. The arithmetic construction
of the group, parametrizations and relative factor formula is an input.

`CharacterRows.block` proves that the rows form a `RegularBlock`. The
trivial row has nonzero factors on its representatives. If two characters
give the same row, cancel the trivial ratio at the columns corresponding
to $0$ and $a$ to obtain equality of their values at every $a$. This
identifies the selected rows with the character group. Finite duality gives
the column count. For two distinct columns, choose a character nontrivial
on their difference. Translating the character group by it permutes the
rows and multiplies every ratio for this pair by the same scalar different
from one. Finally, `blocks_of_characterRows` applies the construction to
any such cover of the essential source locus.
