# The full elliptic expansion of a root incidence condition

This calculation isolates the stable recursion used for an ordinary contribution supported on the systems containing a given root. It allows any set $B$ containing the base roots $M$. It uses the trivial Levi datum and the full fixed centers of `CorootSystem`. Write $Z_R$ for the center of a system $R$.

Suppose $B\subseteq R$ and $n_R=[Z_B:Z_R]$ is finite. `card_retaining` counts the elliptic parameters at $R$ whose child contains $B$. They correspond bijectively to the image of $Z_B$ in the torus modulo $Z_R$. Indeed, a representative of a retaining parameter belongs to $Z_B$ by the defining evaluation equations. Conversely, any point of $Z_B$ belongs to $Z_M$, so it gives a lift. Changing representatives does not affect evaluation on $R$. Its child $R'$ contains $B$, so

$$Z_R\le Z_{R'}\le Z_B,\qquad [Z_{R'}:Z_R] n_{R'}=n_R.$$

In particular the lift is elliptic. The relative index formula for the kernel of the quotient map gives the count $n_R$. The bijection counts parameters even when different parameters give the same child.

For a complex number $z$, `incidenceValue` is $z/n_R$ where $B\subseteq R$, and zero elsewhere. In the full elliptic expansion at $R$, the coefficient for the child $R'$ is $1/[Z_{R'}:Z_R]$. Thus each retaining lift contributes $z/n_R$ after multiplication, giving $z$ in total. If $B$ is absent from $R$, no child contains it and the result is zero. This proves `reconstruct_incidence`.

On any domain of nodes closed under proper elliptic lifts, assume the indices are finite at nodes containing $B$ and the ordinary integrals equal $z$ on these nodes and zero elsewhere. `stable_incidence` follows by uniqueness in `stable_of_reconstruct`. The ordinary values and the index finiteness are hypotheses here.
