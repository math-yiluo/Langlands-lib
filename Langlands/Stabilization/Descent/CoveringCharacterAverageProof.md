# Proof of the projection over compact choices

`coveringCharacterAverage` proves `CoveringCharacterAverageStatement`, the averaging step of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.4.6(3) and the subtraction on pp. 810–811.

## The two actions on the sum

Fix $d$, write $\omega=\omega_d$, and put $C(h)=L_d(T_{d,h}f)$. The transformation law and linearity give $C(h)=\omega(h)^{-1}C(1)$. If $\omega$ is trivial, the average is the average of the constant $C(1)$. The denominator is nonzero since the coset space is finite and nonempty (the lemma `mean_const`).

If $\omega$ is nontrivial, the proof argues by contradiction. Suppose $s=\sum_{x\in H/N}C(r(x))$ is nonzero. For $v\in V$, invariance of $f$ and equivariance of transfer give $\omega(v)C(r(x))=C(r(x))$. Thus $\omega(v)s=s$, so $\omega(v)=1$ by cancelling $s$ (the lemma `trivial_of_fixed`).

For $h\in H$, both $r(hx)^{-1}$ and $h r(x)^{-1}$ represent the same left coset. Triviality of $\omega$ on $N$ gives

$$
\omega(r(hx))^{-1}=\omega(h)\omega(r(x))^{-1}.
$$

This is the lemma `translate`. Consequently $C(r(hx))=\omega(h)C(r(x))$. Left multiplication by $h$ permutes the cosets, so $\omega(h)s=s$. Again cancellation gives $\omega(h)=1$. By hypothesis $\omega$ is also trivial on $R$ and $K$, so the factorization $G=RVHK$ makes it trivial everywhere. This proves that a nontrivial character gives zero average.

## Weighted subtraction

Interchange the two finite sums over the data and the cosets. For each datum, pull the weight outside the coset sum and apply the projection just proved. This gives the weighted sum restricted to trivial characters. Subtract it from the average of $B$ and distribute the average over the difference. Each resulting summand is $b$ by hypothesis, so the normalized sum equals $b$.
