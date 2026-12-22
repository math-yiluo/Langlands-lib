# The diagonal exterior action

`CapRowsStatement` combines the linear splitting in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.6.3–7.6.5 (pp. 126–127), with the degree minus one action of §§7.6.1–7.6.2. It gives a criterion for constructing the exterior actions on the ordinary stalks of the perverse cohomology objects, summed over perverse degree.

Fix a finite type Noetherian scheme $X$ over a finite field or an algebraic closure of a finite field, with $\ell$ invertible, a middle cut and a complex $C$ satisfying `VanishingSteps`. Write $B_n={}^pH^n(C)$. There is a perverse splitting on $X$ and, for every $x$, an equivalence $e$ from the total ordinary stalk of $C$ to the sum of the rows $D_i=\bigoplus_n H^{-i}(B_n)_x$, satisfying `StalkRowCoordinates`. These choices precede the choice of action.

Suppose the total ordinary stalk carries an action of $A=\bigwedge_{\overline{\mathbf Q}_\ell}V$ compatible with its scalar structure, with `LocalCapLift` for the generators. Then the rows carry compatible $A$-module structures. For every $q\in A$ the action on $D_i$ is
\[
 z\longmapsto \operatorname{pr}_i e\bigl(q\cdot e^{-1}(\operatorname{in}_i z)\bigr).
\]
The generators satisfy `TriangularGenerators` in this splitting. Each generator acts on $D_i$ by lowering the perverse index by one (`RowLowering`).

The diagonal formula defines an action because the strict upper rows vanish on inputs supported below them, a consequence of local perverse orthogonality. Entries in the lower rows can be nonzero. The result assumes the total action and the local lifts, and concerns the whole perverse degrees before decomposition by support.
