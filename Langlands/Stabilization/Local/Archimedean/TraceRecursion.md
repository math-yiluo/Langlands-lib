# Recursive character estimates on a regular torus chart

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* II, IX.8.4, printed pp. 1121–1124, define the subtracted spectral character by (4) and apply it to the compact lift in (6). `TraceRecursion` fixes the discrete pair $(\tilde L,\tilde\pi)$ and its real space $X$ of imaginary twists. The index $j$ varies the ambient Levi space. The finite set `lower j` lists the proper intermediate spaces containing $\tilde L$, each of strictly smaller rank in the recursion.

`TraceRow.J` uses `IntertwiningFamily.weightedCharacter` of `RationalWeightedCharacter` with the given roots, intertwining operators, trace and integrated representation. `parameter` converts the twist into the parameter of the operators, with the imaginary factor included there. The motivating test spaces are the torus space with character $\omega$ and the smooth functions supported in a fixed relatively compact open set of the ambient space. The lift $a\mapsto f_a$ in the chart of p. 1122 comes from the function
\[
 (Y,x)\mapsto \omega(x)^{-1}\beta(x)D^{\tilde G}(\exp(Y)\eta)^{-1/2}a(\exp(Y)\eta),
 \qquad \int\beta(x)\,dx=1.
\]
`lift` takes this map as input. `descend` takes the torus test induced by $\phi'^{j}_k(f_a)$ as input, using the quotient interpretation of (4). For an array $u$ the operation `step` is the right side of (6),
\[
 J^{j}_{\tilde L}(\tilde\pi_\xi,f_a) -
 \sum_{k\in\mathrm{lower}(j)}u_k(\mathrm{descend}_{jk}(a),\xi).
\]
Starting with just the $J$ term, `partialValue` applies this operation a prescribed number of times. `value` uses the rank of the ambient space as the number of iterations.

The analytic input `Bounds` has three parts, using `TraceControl`.

* Each ordinary weighted character is smooth with rapid derivative estimates in terms of the compact test seminorms. This is the estimate recalled from Arthur on p. 1123. The scale for compact tests is one.
* The compact lift is controlled in the sense of (5), allowing a separate discriminant loss for each seminorm.
* The proper Levi maps satisfy the scale and seminorm comparisons used after (6), allowing a power loss in the seminorm comparison.

`TraceRecursionStatement` assumes `TraceEstimatesStatement` and these bounds. It states that `value` is the unique solution of the recursion, satisfies (i)–(ii) in the derivative norm formulation, and gives the same estimates for $c\overline{u_j(r(a),\xi)}$ for any controlled test map $r$. In the discrete formula on p. 1121, $r$ includes conjugation of the test with character $\omega^{-1}$ and $c$ is the discrete scalar for the fixed measures. The geometric construction and estimates for the input maps and the discrete trace identity are outside this assertion.
