# Semisimple specialization in a rational twisted orbit closure

`TraceCriterion.semisimpleSpecialization` proves `TraceCriterion.SemisimpleSpecialization` from `CharacterReduction`. Let $F$ be a nonarchimedean local field of characteristic zero, $G$ a connected reductive group as in that statement and $\alpha$ a group scheme automorphism of finite geometric outer order. Given $p\in G(F)$, the proof finds $s$ in the closure of

$$
\{y^{-1}p\alpha(y)\mid y\in G(F)\}
$$

for which the differential of $\operatorname{Int}(s)\circ\alpha$ is semisimple. The closure uses the local field topology on rational points.

## Removing the unipotent part

Write $A_q=d(\operatorname{Int}(q)\circ\alpha)$. The proof packages $A_p$ as a Lie automorphism. `OriginChange.finiteOrder` in `Langlands.Endoscopy.MW.PointedSpaceProof` transfers the finite geometric outer order condition to $\operatorname{Int}(p)\circ\alpha$. The result `periodic_center` from `SpecializationCenter` therefore gives periodicity on the Lie center. Reductivity gives equality of the radical and the center by `Lie.hasCentralRadical_of_isConnectedReductive`.

Now apply `jordan_triple` from `SpecializationTriple`. In the semisimple case, $p$ itself works by taking $y=1$. In the other case the factorization is $A_p=S\exp(\operatorname{ad}e)$, with $S$ semisimple and fixing the two nilpotent directions $e,f$ of a rational triple. Let $E(t)$ be the curve for $e$ in `SpecializationCurves` and set

$$
s=p\,\alpha(E(1))^{-1}.
$$

Since $p=s\alpha(E(1))$, naturality and multiplication of inner automorphisms give $A_p=A_s\operatorname{Ad}(E(1))$ in `factor_ad`. By `exponential_ad`, the final factor equals $\exp(\operatorname{ad}e)$. Cancelling on the right using surjectivity of the inner differential gives $A_s=S$.

## Specializing through rational twisted conjugates

Put $\beta=\operatorname{Int}(s)\circ\alpha$. For $t\ne 0$, `scale` gives $x\in G(F)$ with $\beta(x)=x$ and $\operatorname{Ad}(x)e=t^2e$. Naturality and uniqueness of the exponential give

$$
xE(1)x^{-1}=E(t^2),\qquad \beta(E(t^2))=E(t^2).
$$

The second identity uses $A_se=e$. Each fixed point $z$ of $\beta$ satisfies $zs=s\alpha(z)$ by `fixed_mul`. Applying this to $x$ and $E(t^2)$ yields the identity in `orbit_curve` with $y=x^{-1}$,

$$
y^{-1}p\alpha(y)=x s\alpha(E(1))\alpha(x^{-1})
=s\alpha(xE(1)x^{-1})=E(t^2)s.
$$

Finally, `BruhatTits.DynamicUnipotentContainment.exists_unit_tendsto_pow_zero` supplies $r\in F^\times$ whose powers tend to zero. Taking $t=r^n$ shows that every term $E((r^n)^2)s$ is a rational twisted conjugate. Continuity of $E$ and $E(0)=1$ give convergence to $s$, proving closure membership by `mem_closure_of_tendsto`.
