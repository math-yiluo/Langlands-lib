# Growth of a geometric coefficient modulo the centre

`Langlands.Classification.TemperedProduct.coefficient_bound` is the analytic step in the common exponent argument. It adapts the double coset estimate in `ProductLeviTemperedExponentNecessityProof` to an arbitrary nonarchimedean local field. It needs a geometric formula for one coefficient on the double cosets of powers of a Levi element. It does not assert such a formula for general tempered representations.

## Volume estimate

Write $G=GL_n(F)$, $Z$ for its centre, $P=UM$ for the standard upper block parabolic, $K$ for a compact open subgroup of $G$, and $q:G\to G/Z$. Fix a Levi element $m$ and put $L=U\cap K$, $H=U\cap q^{-1}(q(K))$. Both are compact open in $U$. For $H$, the key point is that any $u\in H$ differs from a $k\in K$ by an ambient scalar. This scalar belongs to $M$, so $k\in P$ and the unipotent part of $k$ equals $u$. This puts the closed subgroup $H$ inside a continuous image of $P\cap K$.

For $t\ge 0$, let $A=m^{-t} L m^t$. The theorem `AllFieldBZ.glBlockModulusHaar` gives $\nu(A)=\delta_P(m)^{-t}\nu(L)$ for Haar measure $\nu$ on $U$. The image of $A$ in the discrete coset space $U/H$ is finite by compactness. Each representative $x\in A$ gives a translate $q(m^t x)q(K)$ in $q(Km^tK)$. Distinct representatives modulo $H$ yield disjoint translates. The lemma `packing` uses `ProductLeviNecessity.card_mul_le_lintegral` to sum over them, and bounds $\nu(A)$ from above by their count times $\nu(H)$. Thus if a nonnegative function is at least $b$ on $q(Km^tK)$, its integral times $\nu(H)$ is at least

$$\delta_P(m)^{-t}\nu(L)\mu(q(K)) b.$$

## Taking the limit

Suppose the absolute coefficient on that double coset equals $d(\sqrt{\delta_P(m)}w)^t$, with $d,w>0$. Apply `lower_bound` to the $(2+\varepsilon)$-power of the absolute coefficient. Temperedness bounds its integral independently of $t$. By `ProductLeviNecessity.le_one_of_forall_pow_mul_le`,

$$\delta_P(m)^{-1}(\sqrt{\delta_P(m)}w)^{2+\varepsilon}\le 1.$$

Continuity at $\varepsilon=0$ gives $w^2\le 1$. No disjointness between different powers is needed.
