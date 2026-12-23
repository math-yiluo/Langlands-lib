# The mixed valuation family

The upper part of the diagram in AGIKMS, Theorem 6.5.1, uses
independent exponents for the moving copies and the residual standard
blocks before restriction to one complex variable. `Mixed.Valuations`
records a vector of integer valuations $H$ on the Levi, a positive
base $q$, and a finite list of continuous norms whose common kernel
$H$ kills. The coordinates of $H$ are indexed by the two sets of
blocks in `Mixed.Parameters`.

`Valuations.twist` uses the `GenericIntertwining.unramifiedCharacter`
convention. Its value at $m$ is

$$\exp\left(-\left(\sum_i p_i H_i(m)\right)\log q\right).$$

This character is trivial on the open common kernel, hence continuous.
Each evaluation is entire in $p$ by the finite sum formula. Its norm
uses the same formula with $p_i$ replaced by $\Re p_i$. The character
at zero is trivial, addition of parameters gives multiplication of
characters, and the ray $jp+s$ gives the $j$th power times the fixed
shift. `include_ray` proves this last identity on inclusion into a
larger unramified family as well.

`Valuations.series` applies these twists to a smooth Levi
representation with the given parabolic and Iwasawa data. The closed
Levi is locally compact, so `Valuations.entireTwists` applies the
calculation above in the compact induction setting. The construction
does not require a choice of quotient integration measure.
