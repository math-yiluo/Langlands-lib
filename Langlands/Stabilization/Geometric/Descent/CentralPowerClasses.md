# Geometric translations whose powers are rational units

Arthur, *A stable trace formula II. Global descent formulas*, §6, pp. 73–75, groups terms using global semisimple classes in (6.2). The following auxiliary argument concerns finiteness within a geometric class. For a central extension the translations between geometric lifts can lie in the geometric torus even when a fixed positive power lies in the image of rational units. This module isolates the group calculation needed in that situation.

For a homomorphism $f:U\to V$ of abelian groups, `powerClasses f n` is the kernel of the $n$th power map on $V/f(U)$. The lemma `mem_powerClasses` tests a representative $v$ by $v^n\in f(U)$.

`finite_powerClasses_of_index` assumes $[U:U^n]$ and $|V[n]|$ finite. Take representatives $r$ in $U$ modulo $U^n$. If $v^n=f(u)$ and $u/r=b^n$, the representative $v/f(b)$ of the same class has power $f(r)$. The set of roots of each $f(r)$ is empty or a translate of $V[n]$. The images of these finitely many finite sets cover the kernel. For $n\ne 0$, `finite_powerClasses` obtains the index hypothesis from finite generation of $U$ by Mathlib's theorem on the power map.

The application still requires a power bound on geometric translations and arithmetic information about the groups of points.
