# Raising a vector fixed by a diagram automorphism

This is a Lie ring argument for computing the sign of a pinned automorphism on a root line, used in the restricted root calculation for Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.3. It uses the elementary root strings of a reduced root datum and the height descent of `DiagramCycleReflection`.

The structure `Raising` specifies sets $V_i$ in a Lie ring, vectors $X_i\in V_i$, and two bracket conditions. Left bracketing with $X_a$ takes $V_b$ into $V_{a+b}$ when the sum is a root. The bracket of $X_a$ and $X_b$ is zero when the sum is neither zero nor a root. The intended $V_i$ are the nonzero vectors of the root lines. The abstract conditions alone do not exclude zero in $V_i$.

Let $C$ preserve the base, and let $A$ preserve the Lie bracket and take each simple $X_a$ to $X_{C(a)}$. If $i$ is a positive root fixed by $C$ and is not of the form $a+C(a)$, `fixed_vector` produces an $A$-fixed member of $V_i$.

The proof inducts on height. A simple root uses its specified vector. Otherwise take the orthogonal simple orbit $B$ of `DiagramCycleDescent`, and first find a fixed vector for the lower positive root obtained by reflection in $B$. In any enumeration of $B$, undo each reflection with `lift`, left bracketing $\langle i,a^\vee\rangle$ times with the corresponding $X_a$. At each step, the current root is positive and has pairing $-\langle i,a^\vee\rangle$ against $a^\vee$. The root string therefore contains every intermediate step, proving membership in the required sets by `raise_string` and `raise_all`.

Distinct members of $B$ cannot sum to a root, since a sum within one orbit would force Cartan entry $-1$. The Jacobi identity now shows that the raising operations commute. Applying $A$ merely permutes the enumeration, with the exponents unchanged. Folding the operations in that permuted order gives the same vector.
