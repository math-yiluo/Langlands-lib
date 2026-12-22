# Finiteness and projection of the transferred coefficients

`AdelicTransferBoundsStatement` isolates the support argument in the lemma
of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.5.7, p. 1216. The source combination satisfies X.5.3. The
local endoscopy hypotheses `TransferRows.Controls` and `TransferRows.Coherent`
are described in `AdelicTransferRows`. No common ramification set for the
support is assumed.

At any admissible level $V$, an unramified target index has the same
coefficient in each infinitesimal block as in the row at $V$. Projection
of the assembled coefficients to $(\nu,c^V)$ keeps exactly the rows with
$\nu'\mapsto\nu$ and $c'^V\mapsto c^V$ in the two label relations of
`AdelicLabelTransfer`, summed first over $c'^V$ and then over $\nu'$.

At fixed $V$, target infinitesimal character and displayed compact types,
only finitely many pairs consisting of a source label pair and a contributing
target constituent occur on those types. The assembled coefficients satisfy
X.5.3(i)–(iv) and the finite length assertion of (v) at global compact
types. The absolute convergence in (v) requires a trace comparison and is
outside this statement.
