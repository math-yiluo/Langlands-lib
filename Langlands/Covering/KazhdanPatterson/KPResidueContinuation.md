# Continuing an identity with a varying vector

The two lemmas in `Langlands.Analysis.Meromorphic` address the dependence of a flat right translate on the spectral parameter. They separate the analytic argument from the particular representation.

## Continuing the evaluation

In `eqOn_of_meromorphic_forms`, let $T_z$ be continuous complex linear forms on a complete Hausdorff locally convex space $V$ with the Baire property. The parameter belongs to $\mathbb C^n$. For every fixed $a$, assume that $T_z(a)$ is meromorphic with common open dense regular domain $U$. Let $f$ be scalar meromorphic with the same regular domain. Suppose $v$ is continuous on the whole parameter space and $e_i(v(z))$ is entire for a separating family of continuous complex linear forms $e_i$. Then
$$
T_z(v(z))=f(z)
$$
on the intersection of $U$ with a nonempty open set implies the identity everywhere on $U$. The proof allows disconnected $U$ and denominators depending on the input vector.

1. **Testing holomorphy.** Restrict $v$ to an entire curve. For an interior point of a unit circle, integrate the vector-valued Cauchy kernel weakly using `exists_hasWeakIntegral_of_continuous_hasCompactSupport` on the closed interval of angles. Each $e_i$ evaluates the normalized integral to the value of the corresponding scalar function, by Cauchy's formula. Separation identifies the integral with the value of the curve. Applying any continuous linear form now gives a scalar Cauchy integral, holomorphic inside the circle. Induction on the dimension and Hartogs' theorem give entire dependence of every linear evaluation of $v$.

2. **Testing boundedness.** For each element $B$ of a countable open basis and natural number $m$, the vectors $b$ with $|T_z(b)|\leq m$ on $B\cap U$ form a closed set. Choose a vector $a$ outside all their boundaries by Baire category. Wherever $T_z(a)$ is locally bounded on $U$, one such closed set contains $a$ in its interior. For any $b$, taking a small nonzero $c$ puts $a+cb$ in the same set. Subtracting gives a local bound for $T_z(b)$.

3. **Extending the forms.** Off the zero set of a local denominator of $T_z(a)$, the preceding bounds hold. For each fixed input, `exists_uniform_extension_of_division` with a singleton index gives a holomorphic extension locally. Limits along $U$ are unique by density. At each point `continuousLinearMapOfTendsto` assembles these limits into a continuous linear form $L_z$. The function $(z,w)\mapsto L_z(v(w))$ is separately holomorphic, so Hartogs gives holomorphy on the diagonal.

4. **Propagating equality.** Let $S$ be the open set where the identity holds locally on $U$. Near each point take a ball with local denominator presentations for $T_z(a)$ and $f$, and let $d$ be the product of their denominators. It is nonzero somewhere in the ball. At a point of $\overline S$ with $d\ne 0$, the extended diagonal and the scalar quotient agree on an open patch of a smaller ball by density of $U$. The identity theorem puts the point in $S$.

   On the original ball define a function equal to zero on $S$ and $d^2$ elsewhere. Off the zeros of $d$ the function locally agrees with one of these holomorphic expressions. At a zero it has derivative zero by the bound $|d|^2$. If the ball meets $S$, the identity theorem makes this function vanish throughout the ball. Hence $S$ contains the dense nonzero locus of $d$ there. This proves that $\overline S$ is open. Connectedness and the initial open patch give $\overline S=\mathbb C^n$, and continuity on $U$ finishes the proof.

## Passing to a limit

`tendsto_apply_varying` uses a countably generated filter. If continuous linear forms converge pointwise and their input vectors converge, their evaluations tend to the limiting form evaluated at the limiting vector. Indeed, along each sequence tending to the filter the values on every fixed input form a bounded set. Banach–Steinhaus gives equicontinuity along that sequence on the Baire space. Split the error into the variation of the input and the pointwise error at its limit. The sequential criterion then gives the filter limit.
