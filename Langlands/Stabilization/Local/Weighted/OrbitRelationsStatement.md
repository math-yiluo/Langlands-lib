# Relations among measured point generators

Mœglin–Waldspurger, volume 1, II.1.5, p. 196, passes from the point integrals with centralizer measures to a linear map on geometric distributions. `OrbitRelationsLaws` isolates the finite relations needed in that passage for a fixed family of Haar measures. It is a derived criterion.

For the bottom twisted space $\tilde M$ and the chosen `PointMeasures` $P$, write $e_p$ for `P.generator p`. The first assertion gives its support in the sense of `Carried` and its value on every test class. This value is the ordinary orbital integral for each row with the bottom discriminant and the prescribed quotient measure. The second assertion splits an arbitrary finite relation $\sum_q c_q e_q=0$ into relations indexed by rational $M(F)$-orbits. The points can be singular. No closedness of their orbits is required.

Suppose that whenever $q$ is rationally conjugate to $p$, there exists a scalar $a$ with $e_q=a e_p$. For each row $g$, the inclusion of kernels in `PointMeasures.Presentation` is then equivalent to

$$
 e_q=a e_p \quad\Longrightarrow\quad D.\mathrm{form}(q,g)=a D.\mathrm{form}(p,g)
$$

for **every** such pair and scalar. Taking $q=p$ and $a=0$ includes the vanishing required at a zero generator. This separates the analytic issue of independent orbits from the comparison of measures and character factors within one orbit. The latter comparison, the scalar rule for the weighted forms and the generation of all carried distributions are separate inputs to the extension in II.1.5.
