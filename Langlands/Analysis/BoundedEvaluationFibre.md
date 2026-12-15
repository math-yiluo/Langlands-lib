# Bounded evaluation and common level sets

`HasBoundedSquareEvaluation μ A s` means that some real constant $C$ satisfies
$$ |f(s)|^2\le C\int |f(x)|^2\,d\mu(x) $$
for every function in a complex subalgebra $A$. The integral uses the Mathlib
convention for nonintegrable functions. Only bounded almost everywhere,
measurable tests are needed below.

For a finite measure on a second-countable space with measurable open sets,
`HasBoundedSquareEvaluation.exists_eq` considers a family of continuous members
of $A$. Suppose there is a conull set $Q$ where each member is real and bounded,
with a separate bound allowed for each member. Then a single $x$ in $Q$ has
$f(x)=f(s)$ for every member. In particular, the hypothesis imposes no prior
reality condition at $s$.

The proof uses the elementary peak polynomial
$$ b_f(x)=B^2-(f(x)-\operatorname{Re}f(s))^2 $$
with $B>0$ strictly larger than the distance from $f(x)$ to $\operatorname{Re}f(s)$
on $Q$. At $s$ this polynomial has value $B^2+(\operatorname{Im} f(s))^2$.
Division by this value gives a test bounded by one on $Q$ with strict inequality
where the values differ. If the strict contraction loci covered $Q$, second
countability would reduce the cover to a countable family. Take finite products
of its tests and raise them to increasing powers, directed jointly by finite
subsets and natural numbers. The products still have value one at $s$. Almost
everywhere a single strictly contracting factor forces convergence to zero, so
dominated convergence contradicts the evaluation inequality. This argument also
gives `HasBoundedSquareEvaluation.exists_common_point` for general contractions.
