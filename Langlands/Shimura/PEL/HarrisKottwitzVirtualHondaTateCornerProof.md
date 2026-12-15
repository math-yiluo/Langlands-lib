# Taking a diagonal matrix unit

`virtualScalarCommutant` proves `VirtualScalarCommutantStatement`. Transport
a diagonal matrix unit to a nonzero idempotent $e$ in the commutant. For
any endomorphism $F$ commuting with the action $\rho$ one has
$eFe=\rho(a)e$, where $a$ is the corresponding diagonal entry in the
matrix describing $F$.

Since virtual Frobenius is $\rho(g)$, `virtualIdempotent` splits $e$
through a virtual twist $Y$ by a projection $q$ and an inclusion $j$.
The formula $\tau(a)=q\rho(a)j$ defines an action because $e=jq$
commutes with $\rho$. Its target is nontrivial since $e\ne0$, hence
the field action is faithful. The intertwining equation for $j$ gives
$\tau(g)$ equal to the virtual Frobenius of $Y$.

If $f$ commutes with $\tau$, then $F=jfq$ commutes with $\rho$ by the
two intertwining identities for the restricted field action. Apply the
diagonal entry calculation to $F$ and compose with $q$ and $j$ to get
$f=\tau(a)$. The reverse implication follows from commutativity of $M$.
