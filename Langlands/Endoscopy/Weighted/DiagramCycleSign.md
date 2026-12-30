# Sign of the first return on a root line

This calculation gives the sign used for the fixed torus in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.3. The root types for that comparison appear in §3.3 of *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*. The proof here works by brackets in the split Lie algebra.

Let $p$ be a split pinning of an affine group, and $C$ a based automorphism of its root datum. A `PinnedAction` is a linear endomorphism $A$ of the Lie algebra that preserves brackets, carries each nonzero root vector to a nonzero vector on the indicated image line, and preserves the pinned vectors under the diagram permutation. These conditions persist under powers.

Assume characteristic zero and local finite type. For a root $i$ of period $n$, `PinnedAction.first_return` proves that $A^n$ acts on the entire weight space of $i$ by the scalar

$$
\begin{cases}
-1 &\text{if some root }a\text{ satisfies }i(x)=2a(x)\text{ on all fixed cocharacters }x,\\
1 &\text{otherwise.}
\end{cases}
$$

First treat a fixed root. If it is positive and cannot be written as $a+C(a)$, `Raising.fixed_vector` and `DiagramCycleLines` give a nonzero fixed vector, so the action is trivial on the line. Negating an exchanged sum gives another exchanged sum. For a negative fixed root outside this case, apply the positive result to its opposite. If $X$ is the chosen vector on the positive line and $Y$ the opposite vector, then $[[X,Y],X]=dX$ with $d\ne0$. Applying $A$ and writing $A(Y)=tY$ gives $t=1$.

If $i=a+C(a)$, fixedness gives $C^2(a)=a$. The summand $a$ has no doubled restriction by `not_double_of_sum`, so it cannot be an exchanged sum for $C^2$. Thus $A^2$ fixes $X_a$. The bracket $[X_a,A(X_a)]$ is nonzero on the line of $i$, and $A$ reverses its arguments, giving the sign $-1$.

Finally apply the fixed-root calculation to $C^n$ and $A^n$. The equivalence `double_iff` of `DiagramCycleDouble` identifies exchange under this first return with doubling on the original fixed cocharacters.
