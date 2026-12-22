# From a local degree minus one lift to the perverse matrix

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.6.1–7.6.5 (pp. 125–127), uses the action near a geometric point and a splitting of the underlying complex. `LocalCapLiftStatement` isolates the passage from such morphisms to `LocalCapMatrix` by naturality of ordinary cohomology under pullback and shifts.

Fix a bounded constructible complex $C$ on a Noetherian scheme $X$, perverse objects $B_n$, a point $x$, and an exterior action on the total ordinary stalk. `LocalCapLift` asks for each generator separately for a Noetherian scheme $Y$, a morphism $g:Y\to X$, a point $y$ above $x$, and a natural identification $\theta$ of the geometric evaluation at $x$ with evaluation at $y$ after pullback of sheaves. For some common integer $c$ all $g^*B_n$ must satisfy the two middle bounds in degree $c$. The generator must be induced in every ordinary degree by a single morphism
\[
 f:g^*C\longrightarrow (g^*C)[-1].
\]
More precisely, `compareStalk` combines $\theta$ with pullback of ordinary cohomology. `capStalkShift` identifies degree $m$ after the shift with degree $m-1$ before the shift. `localCapMap` uses the comparison, the degree $m$ stalk map of $f$, the shift identification and the inverse comparison. In the total direct sum the image of each homogeneous input must be this value in degree $m-1$.

Suppose the inclusions, projections and splitting satisfy `StalkRowCoordinates`. Then `LocalCapMatrix` holds for that splitting. In particular, with input $(i,n)$, row $j$ can only involve column $t$ with $t-j=n-i-1$. The formula for the entry uses the same $f$, the pulled back maps of the summands, and the local perverse objects $(g^*B_n)[c]$. The assertion neither constructs the geometric lifts nor assumes a global lift of each generator. It does not address the decomposition by support of the diagonal row action.
