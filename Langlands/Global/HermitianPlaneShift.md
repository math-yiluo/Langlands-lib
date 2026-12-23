# Translating the last coordinate on a summand

For a scalar $e$ and additive subgroup $I$, `IsPlaneReciprocal` asks for
a function $\varphi$ such that, for $y-1\in I$,

$$
\varphi(y)-1\in I,\qquad e\,\sigma(y)\varphi(y)=e\,1.
$$

Assume $I$ is compact open, stable under $e$ and the continuous
involution, and that $e$ is idempotent with continuous scalar action.
In a Hausdorff topological ring `HasPlanePivot.exists_reciprocal`
constructs a continuous such function from the pivot condition of
`HermitianPlaneLift`. Replace $y-1$ by zero outside $I$, project this
perturbation by $e$, add one and invert. The inverse error lies in the
compact group $I$, so its closed graph gives continuity. Applying the
involution gives the required reciprocal.

`planeShift` sends $(x,y,z)$ to $(x,y,\varphi(y)a+z)$. The inverse
uses $-a$. For continuous $\varphi$ this preserves additive Haar
measure under the local compactness, second countability and Borel
hypotheses of `measurePreserving_planeShift`. The proof splits Haar
measure twice using `exists_addHaar_prod_right` and applies translation
invariance at each fixed $y$.

When $ea=a$ and $y-1\in I$, `IsPlaneReciprocal.shift_value` computes
the change in Hermitian value as $a+\sigma(a)$. For two integral
parameters $b,d$ with $e(b-d)=b-d$, take $a=\sigma(b-d)$ and $I=nO$.
`IsPlaneCongruenceLevel.shift_preimage` identifies the preimage of the
orbit at $d$ with the orbit at $b$. The shift preserves the complementary
coordinates and changes the displacement from the level vector by a
grid vector. The orbit criterion of `HermitianPlaneLift` gives the
forward inclusion and the inverse shift gives the reverse inclusion.
