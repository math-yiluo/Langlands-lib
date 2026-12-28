# Stable classes in a geometric class with bounded semisimple lifts

This module addresses the global stable classes entering the semisimple grouping in Arthur, *A stable trace formula II. Global descent formulas*, §6, pp. 73–75, (6.2). The argument uses the stable comparison for a z-extension from §2. A geometric conjugacy class can split into stable classes when the full centralizer is disconnected.

Let $q:G\to Q$ be a central quotient with induced kernel $i:Z\to G$. Given a geometric class $d$ of $Q$, `stableClassesOver` consists of the sets of rational points stably conjugate to $q(y)$ for semisimple rational $y$ bounded outside $S$ with $q(y)$ in $d$.

`finite_stableClassesOver` assumes a simply connected derived group upstairs, a number field, a finite set containing the infinite places, hyperspecial levels outside it, and finite generation of the corresponding central units. If the set is nonempty, fix one bounded lift $x$. For each stable class choose a lift $y$ and a geometric multiplier $z$ with $y$ geometrically conjugate to $i(z)x$. The possible classes of $z$ modulo central units form a finite set by `finite_geometric_translation_classes`.

To prove injectivity of this assignment, `translation_of_same_coset` takes the ratio of two multipliers representing the same coset. It gives a rational unit $u$ with $y$ geometrically conjugate to $i(u)y'$. For any rational point downstairs, choose a rational lift $b$. By the z-extension criterion, stable conjugacy to $q(y')$ gives geometric conjugacy of $y'$ to $i(v)b$ for some rational $v$. Multiplying by $i(u)$ supplies the multiplier $uv$ for $y$. Applying the criterion again proves the inclusion `stable_of_translation`. Interchanging the lifts gives equality of the sets of stable conjugates.

`finite_stableClasses_of_lifts` takes the finite union over a finite geometric image. It requires bounded semisimple lifts of the points under consideration. It gives no assertion about the number of rational conjugacy classes in a stable class.
