# The associated L-parameter on conjugacy classes

`Langlands.Endoscopy.Parameter.associatedL` proves `AssociatedLStatement` for either place type, any topological group $W$, any dimension $N$ and any supplied positive continuous multiplicative norm $\nu$. It gives the unique map on classes that sends every representative $\psi$ to the class of

$$
\phi_\psi(x)=\psi\bigl(x,D(\operatorname{pr}_W x)\bigr),\qquad
D(w)=\operatorname{diag}(t(w),t(w)^{-1}),\quad t(w)=\sqrt{\nu(w)}.
$$

This is the substitution for $\mathrm{GL}_N(E)$ in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.5, printed p. 19 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The proof below verifies the parameter conditions directly from `LocalGL`. Its representative-level theorem `isL_associatedHom` uses just `IsRepresentation`. Boundedness of the original Weil image is part of the A-parameter input on classes and no bound on the twisted image is asserted.

## Semisimplicity on the Arthur torus

Fix $w$ and put $A=\psi(1,D(w))$. By multiplicativity, $A^n=\psi(1,D(w^n))$. By `AlgebraicA` each entry is a polynomial $p$ evaluated on the entries $x_n$ of the identity and $D(w^n)$. Each coordinate of $x_n$ is identically zero or has the form $a^n$ with $a$ equal to $1$, $t(w)$ or $t(w)^{-1}$. Thus the entries of the powers are linear combinations of geometric sequences, as expected from the weights of the algebraic torus.

`finite_ratios` proves the needed consequence directly. For any $b\in\mathbb C$ there is a finite set $S$ such that every polynomial $q=\sum_n q_n X^n$ vanishing on $S$ satisfies

$$\sum_n q_n b^n p(x_n)=0.$$

For constant $p=c$ the sum is $c q(b)$. For addition take the union of the two sets. Multiplication by a coordinate either kills the sequence or replaces $b$ by $ba$ in the induction hypothesis.

`torus_semisimple` applies this with $b=1$ and takes the union $T$ of the sets over the matrix entries. The polynomial $Q=\prod_{a\in T}(X-a)$ annihilates $A$ entrywise. Each ratio occurs only once in this product, even when different weights give the same value at $w$. Thus $Q$ is separable and hence squarefree. Transporting $Q(A)=0$ through `Matrix.toLinAlgEquiv'` gives semisimplicity by `Module.End.isSemisimple_of_squarefree_aeval_eq_zero`.

## Validity and descent

The Weil restriction is the product of the original Weil action and `torusHom`, the map $w\mapsto\psi(1,D(w))$. These factors commute because their arguments lie in separate direct factors. `Module.End.IsSemisimple.mul_of_commute` therefore gives semisimplicity of the product. The torus entries are continuous by polynomial evaluation and positivity of $t$. The inverse matrix is continuous as well, by evaluating the same homomorphism at $w^{-1}$. This proves continuity into the units, and multiplication by the continuous original Weil action preserves it.

On a Deligne argument the Weil projection is one for either place type. `associated_algebraic` substitutes the entries of the identity for the Arthur variables, keeping the Deligne variables unchanged. This gives the required polynomial on the Deligne factor, including the dummy argument at infinity.

Finally `associatedClass` reuses each intertwiner at $(x,D(\operatorname{pr}_W x))$. Its value on a representative is the prescribed class by definition. Any other map satisfying `RealizesAssociated` has the same value there, since the proofs of `IsL` in the subtype are irrelevant. Quotient induction and function extensionality give uniqueness.
