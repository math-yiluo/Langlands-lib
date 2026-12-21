# Continuity of a continued Jacquet functional

The holomorphic continuation of the Jacquet integral in AGIKMS v3 §1.8, p. 27 is used here in the sense of `Continues`, on every flat family of smooth sections. The purpose of this auxiliary result is to justify evaluating the continued functional on limits of smooth vectors. The argument uses absolute convergence in an initial open region, which can be disjoint from the specialization point.

Let $K_x$ be continuous complex linear forms on a first countable barrelled space $E$ and assume $x\mapsto K_x(v)$ is integrable for every $v$. The function
$$
 p(v)=\int |K_x(v)|\,d\mu(x)
$$
is a seminorm by the triangle inequality and homogeneity. `integralSeminorm_continuous` obtains lower semicontinuity by applying Fatou's lemma to the neighbourhood filter at $v$. The integrand converges pointwise by continuity of each $K_x$. The barrelled space property promotes lower semicontinuity to continuity. Hence a linear form obtained by integration is continuous by the bound by $p$ at zero. No common integrable bound over the test vectors is assumed.

`Continues.continuous_project` works on the Fréchet space of a `Presentation`. It is barrelled by completeness, metrizability and the Baire theorem. At fixed $z$ in the initial region the Jacquet kernel on the flat transport of a projected section is the product of two fixed scalars, the height exponential and inverse character, with the inducing functional applied at $n^{-1}w_0$. Assuming continuity of these last evaluations, the integral argument gives continuity in the initial region. `ContinuousForms.propagate` and analyticity of all the flat evaluations then give continuity at zero.

For a unitary inducing action, `smoothPresentation` takes the identity projection on the smooth induction with its Fréchet topology. `Continues.continuous_of_one` reduces the evaluation hypothesis to the identity of the group using continuity of translation. Continuity of the inducing form in Hilbert norm suffices by continuity of smooth evaluation, and holds automatically in finite dimension. The more general statement only requires continuity of the composite on smooth sections, allowing the inducing form to be unbounded in Hilbert norm. These results assume the analytic continuation exists.
